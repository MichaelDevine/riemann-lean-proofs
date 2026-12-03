#!/usr/bin/env python3
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
# SPDX-License-Identifier: Apache-2.0
"""Build or resume the two-window RH distinct-zero proof with Lean 4.35.
LEAN_PREFIX and LEAN_RUNTIME select the verifier toolchain and unmodified runtime.
SIMPLE_OLEANS optionally names the extracted verified simple-proof build directory.
"""
import argparse
import fnmatch
import json
import math
import os
import re
import subprocess
import sys
import time
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from pathlib import Path
from build_cache import BuildCache, artifact, digest, write_json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("root", type=Path)
parser.add_argument("--only", metavar="MODULE")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--dry-run", action="store_true", help="display the source dependency order")
mode.add_argument("--prepare-only", action="store_true", help="verify and seed cached objects without compiling")
mode.add_argument("--audit-only", action="store_true", help="audit a complete validated build without compiling modules")
options = parser.parse_args()
ROOT = options.root.resolve()
ONLY = options.only
if ONLY and options.audit_only:
    parser.error("--audit-only applies to the complete distinct proof")
if not {"LEAN_PREFIX", "LEAN_RUNTIME"} <= os.environ.keys():
    parser.error("Set LEAN_PREFIX and LEAN_RUNTIME")
PREFIX = Path(os.environ['LEAN_PREFIX']).resolve()
RUNTIME = Path(os.environ['LEAN_RUNTIME']).resolve()
TIME = Path(os.sep, 'usr', 'bin', 'time')
MEMINFO = Path(os.sep, 'proc', 'meminfo')
LEAN = PREFIX / 'bin' / 'lean'
SRC, BUILD = ROOT / 'src', ROOT / 'build'
NOTES = BUILD / 'transcripts'
CPU_COUNT = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1

def mem_field_gib(field):
    if MEMINFO.is_file():
        for ln in open(MEMINFO):
            if ln.startswith(field):
                return int(ln.split()[1]) / 1048576
    return 64.0

MAX_JOBS = int(os.environ.get('MAX_JOBS', str(CPU_COUNT)))
if MAX_JOBS < 1:
    parser.error('MAX_JOBS must be positive')
def cgroup_gib(field):
    value = (Path(os.sep, "sys", "fs", "cgroup") / field)
    if value.is_file():
        raw = value.read_text().strip()
        if raw != "max":
            return int(raw) / (1024 ** 3)
    return math.inf

PHYSICAL_GIB = min(mem_field_gib("MemTotal:"), cgroup_gib("memory.max"))
MIN_FREE_GIB = float(os.environ.get("MIN_FREE_GIB", "10"))
RESERVE_CAP = float(os.environ.get("RESERVE_CAP", str(max(0, PHYSICAL_GIB - MIN_FREE_GIB))))
if not math.isfinite(MIN_FREE_GIB) or MIN_FREE_GIB < 0 or not math.isfinite(RESERVE_CAP) or RESERVE_CAP < 0:
    parser.error("RESERVE_CAP and MIN_FREE_GIB must be nonnegative finite GiB values")
EFFECTIVE_CAP = min(RESERVE_CAP, PHYSICAL_GIB - MIN_FREE_GIB)

# GiB per process. Successful simple/partial-distinct RSS observations include 10% headroom.
HEAVY = {'ClippedAnnihilator': 8,
 'ClippedBernstein': 8,
 'ClippedBetaIntegral': 8,
 'ClippedClosure': 4,
 'ClippedCoeffBridge': 8,
 'ClippedComplement': 8,
 'ClippedContinuousRows': 8,
 'ClippedCorners': 8,
 'ClippedGridExpansion': 8,
 'ClippedHighApprox': 8,
 'ClippedHighGram': 8,
 'ClippedLegendre': 8,
 'ClippedLowAnnihilator': 8,
 'ClippedMarkedRow': 8,
 'ClippedMoments': 8,
 'ClippedNativeRepresenter': 8,
 'ClippedPhysicalGram': 8,
 'ClippedPolynomialProvider': 8,
 'ClippedResidualInput': 8,
 'ClippedTableBridge': 8,
 'ClippedWordResponse': 8,
 'CrossStratumOutDegree': 8,
 'DistinctBankCheck_ExY1': 8,
 'DistinctBankCheck_ExZ2': 8,
 'DistinctBankCheck_Z3': 8,
 'DistinctBankCheck_Z4': 8,
 'DistinctBankCheck_Z5': 8,
 'DistinctBankData_ExY1': 8,
 'DistinctBankData_ExZ2': 8,
 'DistinctBankData_Z3': 8,
 'DistinctBankData_Z4': 8,
 'DistinctBankData_Z5': 8,
 'DistinctBankHelper': 8,
 'DistinctBankPack_ExY1_S0': 8,
 'DistinctBankPack_ExY1_S1': 8,
 'DistinctBankPack_ExZ2_S0': 8,
 'DistinctBankPack_ExZ2_S1': 8,
 'DistinctBankPack_Z3_S0': 8,
 'DistinctBankPack_Z3_S1': 8,
 'DistinctBankPack_Z3_S2': 8,
 'DistinctBankPack_Z3_S3': 8,
 'DistinctBankPack_Z3_S4': 8,
 'DistinctBankPack_Z3_S5': 8,
 'DistinctBankPack_Z3_S6': 8,
 'DistinctBankPack_Z3_S7': 8,
 'DistinctBankPack_Z3_S8': 8,
 'DistinctBankPack_Z3_S9': 8,
 'DistinctBankPack_Z4_S0': 8,
 'DistinctBankPack_Z4_S1': 8,
 'DistinctBankPack_Z4_S2': 8,
 'DistinctBankPack_Z4_S3': 8,
 'DistinctBankPack_Z4_S4': 8,
 'DistinctBankPack_Z4_S5': 8,
 'DistinctBankPack_Z4_S6': 8,
 'DistinctBankPack_Z4_S7': 8,
 'DistinctBankPack_Z4_S8': 8,
 'DistinctBankPack_Z4_S9': 8,
 'DistinctBankPack_Z5_S0': 8,
 'DistinctBankPack_Z5_S1': 8,
 'DistinctBankPack_Z5_S2': 8,
 'DistinctBankPack_Z5_S3': 8,
 'DistinctBankPack_Z5_S4': 8,
 'DistinctBankPack_Z5_S5': 8,
 'DistinctBankPack_Z5_S6': 8,
 'DistinctBankPack_Z5_S7': 8,
 'DistinctBankPack_Z5_S8': 8,
 'DistinctBankPack_Z5_S9': 8,
 'DistinctBlock6Elab': 9,
 'DistinctCheckExY1_0': 34,
 'DistinctCheckExY1_1': 34,
 'DistinctCheckExY1_2': 34,
 'DistinctCheckExY1_3': 34,
 'DistinctCheckExY1_4': 34,
 'DistinctCheckExY1_5': 34,
 'DistinctCheckExY1_6': 34,
 'DistinctCheckExY1_7': 34,
 'DistinctCheckExZ2_0': 34,
 'DistinctCheckExZ2_1': 34,
 'DistinctCheckExZ2_2': 34,
 'DistinctCheckExZ2_3': 34,
 'DistinctCheckExZ2_4': 34,
 'DistinctCheckExZ2_5': 34,
 'DistinctCheckExZ2_6': 34,
 'DistinctCheckExZ2_7': 34,
 'DistinctCheckExZ3_LF_0': 38,
 'DistinctCheckExZ3_LF_1': 38,
 'DistinctCheckExZ3_LF_2': 38,
 'DistinctCheckExZ3_LF_3': 38,
 'DistinctCheckExZ3_LF_4': 38,
 'DistinctCheckExZ3_LF_5': 38,
 'DistinctCheckExZ3_LF_6': 38,
 'DistinctCheckExZ3_LF_7': 38,
 'DistinctCheckExZ3_LF_8': 38,
 'DistinctCheckExZ3_LF_9': 38,
 'DistinctCheckExZ3_Mix0': 34,
 'DistinctCheckExZ3_Mix1': 34,
 'DistinctCheckExZ3_Mix2': 34,
 'DistinctCheckExZ3_Mix3': 34,
 'DistinctCheckExZ3_Mix4': 34,
 'DistinctCheckExZ3_Mix5': 34,
 'DistinctCheckExZ3_Mix6': 34,
 'DistinctCheckExZ3_Mix7': 34,
 'DistinctCheckExZ3_Mix8': 34,
 'DistinctCheckExZ3_Mix9': 34,
 'DistinctCheckExZ3_VB': 16,
 'DistinctCheckExZ4_LF_0': 38,
 'DistinctCheckExZ4_LF_1': 38,
 'DistinctCheckExZ4_LF_2': 38,
 'DistinctCheckExZ4_LF_3': 38,
 'DistinctCheckExZ4_LF_4': 38,
 'DistinctCheckExZ4_LF_5': 38,
 'DistinctCheckExZ4_LF_6': 38,
 'DistinctCheckExZ4_LF_7': 38,
 'DistinctCheckExZ4_LF_8': 38,
 'DistinctCheckExZ4_LF_9': 38,
 'DistinctCheckExZ4_Mix0': 34,
 'DistinctCheckExZ4_Mix1': 34,
 'DistinctCheckExZ4_Mix2': 34,
 'DistinctCheckExZ4_Mix3': 34,
 'DistinctCheckExZ4_Mix4': 34,
 'DistinctCheckExZ4_Mix5': 34,
 'DistinctCheckExZ4_Mix6': 34,
 'DistinctCheckExZ4_Mix7': 34,
 'DistinctCheckExZ4_Mix8': 34,
 'DistinctCheckExZ4_Mix9': 34,
 'DistinctCheckExZ4_VB': 16,
 'DistinctCheckExZ5_LF_0': 38,
 'DistinctCheckExZ5_LF_1': 38,
 'DistinctCheckExZ5_LF_2': 38,
 'DistinctCheckExZ5_LF_3': 38,
 'DistinctCheckExZ5_LF_4': 38,
 'DistinctCheckExZ5_LF_5': 38,
 'DistinctCheckExZ5_LF_6': 38,
 'DistinctCheckExZ5_LF_7': 38,
 'DistinctCheckExZ5_LF_8': 38,
 'DistinctCheckExZ5_LF_9': 38,
 'DistinctCheckExZ5_Mix0': 34,
 'DistinctCheckExZ5_Mix1': 34,
 'DistinctCheckExZ5_Mix2': 34,
 'DistinctCheckExZ5_Mix3': 34,
 'DistinctCheckExZ5_Mix4': 34,
 'DistinctCheckExZ5_Mix5': 34,
 'DistinctCheckExZ5_Mix6': 34,
 'DistinctCheckExZ5_Mix7': 34,
 'DistinctCheckExZ5_Mix8': 34,
 'DistinctCheckExZ5_Mix9': 34,
 'DistinctCheckExZ5_VB': 16,
 'DistinctCheckOptZ3_FH_1': 36,
 'DistinctCheckOptZ3_FH_2': 36,
 'DistinctCheckOptZ3_FH_3': 36,
 'DistinctCheckOptZ3_FH_4': 36,
 'DistinctCheckOptZ3_FH_5': 36,
 'DistinctCheckOptZ3_FH_6': 36,
 'DistinctCheckOptZ3_FH_7': 36,
 'DistinctCheckOptZ3_FH_8': 36,
 'DistinctCheckOptZ3_FH_9': 36,
 'DistinctCheckOptZ3_LF3': 41,
 'DistinctCheckOptZ3_PPT_1': 32,
 'DistinctCheckOptZ3_PPT_2': 32,
 'DistinctCheckOptZ3_PPT_3': 32,
 'DistinctCheckOptZ3_PPT_4': 32,
 'DistinctCheckOptZ3_PPT_5': 32,
 'DistinctCheckOptZ4_FH_1': 36,
 'DistinctCheckOptZ4_FH_2': 36,
 'DistinctCheckOptZ4_FH_3': 36,
 'DistinctCheckOptZ4_FH_4': 36,
 'DistinctCheckOptZ4_FH_5': 36,
 'DistinctCheckOptZ4_FH_6': 36,
 'DistinctCheckOptZ4_FH_7': 36,
 'DistinctCheckOptZ4_FH_8': 36,
 'DistinctCheckOptZ4_FH_9': 36,
 'DistinctCheckOptZ4_LF3': 39,
 'DistinctCheckOptZ4_PPT_1': 32,
 'DistinctCheckOptZ4_PPT_2': 32,
 'DistinctCheckOptZ4_PPT_3': 32,
 'DistinctCheckOptZ4_PPT_4': 32,
 'DistinctCheckOptZ4_PPT_5': 32,
 'DistinctCheckOptZ5_FH_1': 36,
 'DistinctCheckOptZ5_FH_2': 36,
 'DistinctCheckOptZ5_FH_3': 36,
 'DistinctCheckOptZ5_FH_4': 36,
 'DistinctCheckOptZ5_FH_5': 36,
 'DistinctCheckOptZ5_FH_6': 36,
 'DistinctCheckOptZ5_FH_7': 36,
 'DistinctCheckOptZ5_FH_8': 36,
 'DistinctCheckOptZ5_FH_9': 36,
 'DistinctCheckOptZ5_LF3': 39,
 'DistinctCheckOptZ5_PPT_1': 32,
 'DistinctCheckOptZ5_PPT_2': 32,
 'DistinctCheckOptZ5_PPT_3': 32,
 'DistinctCheckOptZ5_PPT_4': 32,
 'DistinctCheckOptZ5_PPT_5': 32,
 'DistinctCholData_M1': 10,
 'DistinctCholData_P2': 10,
 'DistinctCholData_P3': 10,
 'DistinctCholData_P4': 10,
 'DistinctCholData_P5': 10,
 'DistinctChol_M1_S0': 14,
 'DistinctChol_M1_S1': 13,
 'DistinctChol_M1_S2': 12,
 'DistinctChol_M1_S3a': 9,
 'DistinctChol_M1_S3b': 9,
 'DistinctChol_M1_S4a': 9,
 'DistinctChol_M1_S4b': 9,
 'DistinctChol_P2_S0': 14,
 'DistinctChol_P2_S1': 13,
 'DistinctChol_P2_S2': 12,
 'DistinctChol_P2_S3a': 9,
 'DistinctChol_P2_S3b': 9,
 'DistinctChol_P2_S4a': 9,
 'DistinctChol_P2_S4b': 9,
 'DistinctChol_P3_S0': 14,
 'DistinctChol_P3_S1': 13,
 'DistinctChol_P3_S2': 12,
 'DistinctChol_P3_S3a': 9,
 'DistinctChol_P3_S3b': 9,
 'DistinctChol_P3_S4a': 9,
 'DistinctChol_P3_S4b': 9,
 'DistinctChol_P4_S0': 14,
 'DistinctChol_P4_S1': 13,
 'DistinctChol_P4_S2': 12,
 'DistinctChol_P4_S3a': 9,
 'DistinctChol_P4_S3b': 9,
 'DistinctChol_P4_S4a': 9,
 'DistinctChol_P4_S4b': 9,
 'DistinctChol_P5_S0': 14,
 'DistinctChol_P5_S1': 13,
 'DistinctChol_P5_S2': 12,
 'DistinctChol_P5_S3a': 9,
 'DistinctChol_P5_S3b': 9,
 'DistinctChol_P5_S4a': 9,
 'DistinctChol_P5_S4b': 9,
 'DistinctData5': 8,
 'DistinctLinKMP5': 18,
 'DistinctLinYZ12': 14,
 'DistinctLinZ3': 14,
 'DistinctLinZ4': 14,
 'DistinctLinZ5': 14,
 'DistinctMultiStrata580': 8,
 'DistinctPos_M1': 12,
 'DistinctPos_P2': 12,
 'DistinctPos_P3': 12,
 'DistinctPos_P4': 12,
 'DistinctPos_P5': 12,
 'DistinctPriceBlock6': 9,
 'DistinctPriceC5': 8,
 'DistinctPriceG5': 6,
 'DistinctPriceO5': 16,
 'DistinctPriceVM1': 5,
 'DistinctTrialKMP5': 12,
 'DistinctTrialYZ5': 11,
 'DistinctVM1Data': 6,
 'DistinctVM1Dot_S0': 5,
 'DistinctVM1Dot_S1': 5,
 'DistinctVM1Dot_S2': 5,
 'DistinctVM1Pack_S0': 5,
 'DistinctVM1Pack_S1': 5,
 'DistinctVM1Pack_S2': 5,
 'DistinctVM1Pack_S3': 5,
 'DistinctVM1Pack_S4': 5,
 'FiniteCoreGuard': 8,
 'FreePrimeIntegrals': 8,
 'Frontier318CheckRows': 2,
 'Frontier318Data': 10,
 'Frontier318Dot': 2,
 'Frontier318GramRepair': 8,
 'Frontier318IntegerInputs': 8,
 'Frontier318Linear': 2,
 'Frontier318LinearSound': 8,
 'Frontier318Materialize': 2,
 'Frontier318Matrices': 8,
 'Frontier318MatrixDefs': 8,
 'Frontier318Numbers': 8,
 'Frontier318Packed': 8,
 'Frontier318Pivot': 8,
 'Frontier318Price': 8,
 'Frontier318Product': 2,
 'Frontier318ProductSound': 8,
 'Frontier318Repair': 8,
 'Frontier318RowSurplus': 8,
 'Frontier318SparseRadix': 8,
 'Frontier318Symmetry': 8,
 'Frontier318Trace': 8,
 'Frontier318WordCache': 8,
 'Frontier580Assembly': 8,
 'Frontier580BankForms': 8,
 'Frontier580Blocks5': 8,
 'Frontier580Character': 8,
 'Frontier580Data5': 2,
 'Frontier580IntAssembly': 8,
 'Frontier580IntBridge': 8,
 'Frontier580LFPieces': 8,
 'Frontier580LFScatter': 8,
 'Frontier580LFSpecs': 8,
 'Frontier580LFTrees': 8,
 'Frontier580Marks': 10,
 'Frontier580Masks': 8,
 'Frontier580ProductHelper': 8,
 'Frontier580Right4': 12,
 'Frontier580Supports': 8,
 'Frontier580Windows': 8,
 'Frontier580WordIndex': 10,
 'Frontier580WordLookup': 8,
 'FrontierActualOrdinary': 9,
 'FrontierAssembly': 8,
 'FrontierAtomLinear': 8,
 'FrontierBankForms': 8,
 'FrontierBoxKernel': 8,
 'FrontierBoxRecursion': 8,
 'FrontierBoxStep': 8,
 'FrontierCDeadWords': 8,
 'FrontierCFast5': 9,
 'FrontierCFast5Data': 9,
 'FrontierCFast5Join': 10,
 'FrontierCFast5Reduced': 10,
 'FrontierCFast5ReducedProof': 10,
 'FrontierCFast5ShJoin': 9,
 'FrontierCFast5SharedRight': 13,
 'FrontierCFast5SharedSh': 15,
 'FrontierCFast5SharedTrees': 10,
 'FrontierCFast5TreeEq': 10,
 'FrontierCFast5_B0': 10,
 'FrontierCFast5_B0_Rows0': 10,
 'FrontierCFast5_B0_Rows1': 10,
 'FrontierCFast5_B0_Single0': 10,
 'FrontierCFast5_B0_Single1': 10,
 'FrontierCFast5_B0_Single10': 10,
 'FrontierCFast5_B0_Single11': 10,
 'FrontierCFast5_B0_Single12': 10,
 'FrontierCFast5_B0_Single13': 10,
 'FrontierCFast5_B0_Single14': 10,
 'FrontierCFast5_B0_Single15': 10,
 'FrontierCFast5_B0_Single16': 10,
 'FrontierCFast5_B0_Single2': 10,
 'FrontierCFast5_B0_Single3': 10,
 'FrontierCFast5_B0_Single4': 10,
 'FrontierCFast5_B0_Single5': 10,
 'FrontierCFast5_B0_Single6': 10,
 'FrontierCFast5_B0_Single7': 10,
 'FrontierCFast5_B0_Single8': 10,
 'FrontierCFast5_B0_Single9': 10,
 'FrontierCFast5_B1': 10,
 'FrontierCFast5_B1_Rows0': 10,
 'FrontierCFast5_B1_Rows1': 10,
 'FrontierCFast5_B1_Single17': 10,
 'FrontierCFast5_B1_Single18': 10,
 'FrontierCFast5_B1_Single19': 10,
 'FrontierCFast5_B1_Single20': 10,
 'FrontierCFast5_B1_Single21': 10,
 'FrontierCFast5_B1_Single22': 10,
 'FrontierCFast5_B1_Single23': 10,
 'FrontierCFast5_B1_Single24': 10,
 'FrontierCFast5_B1_Single25': 10,
 'FrontierCFast5_B1_Single26': 10,
 'FrontierCFast5_B1_Single27': 10,
 'FrontierCFast5_B1_Single28': 10,
 'FrontierCFast5_B1_Single29': 10,
 'FrontierCFast5_B1_Single30': 10,
 'FrontierCFast5_B1_Single31': 10,
 'FrontierCFast5_B1_Single32': 10,
 'FrontierCFast5_B1_Single33': 10,
 'FrontierCFast5_B2': 10,
 'FrontierCFast5_B2_Rows0': 10,
 'FrontierCFast5_B2_Rows1': 20,
 'FrontierCFast5_B2_Single34': 10,
 'FrontierCFast5_B2_Single35': 10,
 'FrontierCFast5_B2_Single36': 10,
 'FrontierCFast5_B2_Single37': 10,
 'FrontierCFast5_B2_Single38': 10,
 'FrontierCFast5_B2_Single39': 10,
 'FrontierCFast5_B2_Single40': 10,
 'FrontierCFast5_B2_Single41': 10,
 'FrontierCFast5_B3': 9,
 'FrontierCFast5_B3_Rows0': 9,
 'FrontierCFast5_B3_Rows1': 9,
 'FrontierCFast5_B3_Single50': 10,
 'FrontierCFast5_B3_Single51': 10,
 'FrontierCFast5_B3_Single52': 10,
 'FrontierCFast5_B3_Single53': 10,
 'FrontierCFast5_B3_Single54': 10,
 'FrontierCFast5_B3_Single55': 10,
 'FrontierCFast5_B3_Single56': 10,
 'FrontierCFast5_B3_Single57': 10,
 'FrontierCFast5_B3_Single58': 10,
 'FrontierCFast5_B3_Single59': 10,
 'FrontierCFast5_B3_Single60': 10,
 'FrontierCFast5_B3_Single61': 10,
 'FrontierCFast5_B3_Single62': 10,
 'FrontierCFast5_B3_Single63': 10,
 'FrontierCFast5_B3_Single64': 10,
 'FrontierCFast5_B3_Single65': 10,
 'FrontierCFast5_B4': 10,
 'FrontierCFast5_B4_Rows0': 10,
 'FrontierCFast5_B4_Rows1': 10,
 'FrontierCFast5_B4_Single66': 10,
 'FrontierCFast5_B4_Single67': 10,
 'FrontierCFast5_B4_Single68': 10,
 'FrontierCFast5_B4_Single69': 10,
 'FrontierCFast5_B4_Single70': 10,
 'FrontierCFast5_B4_Single71': 10,
 'FrontierCFast5_B4_Single72': 10,
 'FrontierCFast5_B4_Single73': 10,
 'FrontierCFast5_B4_Single74': 10,
 'FrontierCFast5_B4_Single75': 10,
 'FrontierCFast5_B4_Single76': 10,
 'FrontierCFast5_B4_Single77': 10,
 'FrontierCFast5_B4_Single78': 10,
 'FrontierCFast5_B4_Single79': 10,
 'FrontierCFast5_B4_Single80': 10,
 'FrontierCFast5_B4_Single81': 10,
 'FrontierCFast5_B5': 10,
 'FrontierCFast5_B5_Rows0': 10,
 'FrontierCFast5_B5_Rows1': 20,
 'FrontierCFast5_B5_Single82': 10,
 'FrontierCFast5_B5_Single83': 10,
 'FrontierCFast5_B5_Single84': 10,
 'FrontierCFast5_B5_Single85': 10,
 'FrontierCFast5_B5_Single86': 10,
 'FrontierCFast5_B5_Single87': 10,
 'FrontierCFast5_B5_Single88': 10,
 'FrontierCFast5_B5_Single89': 10,
 'FrontierCFast5_B6': 10,
 'FrontierCFast5_B6_Rows0': 20,
 'FrontierCFast5_B6_Rows1': 10,
 'FrontierCFast5_B6_Single106': 10,
 'FrontierCFast5_B6_Single107': 10,
 'FrontierCFast5_B6_Single108': 10,
 'FrontierCFast5_B6_Single109': 10,
 'FrontierCFast5_B6_Single110': 10,
 'FrontierCFast5_B6_Single111': 10,
 'FrontierCFast5_B6_Single112': 10,
 'FrontierCFast5_B6_Single113': 10,
 'FrontierCFast5_B7': 10,
 'FrontierCFast5_B7_Rows0': 10,
 'FrontierCFast5_B7_Rows1': 20,
 'FrontierCFast5_B7_Single114': 10,
 'FrontierCFast5_B7_Single115': 10,
 'FrontierCFast5_B7_Single116': 10,
 'FrontierCFast5_B7_Single117': 10,
 'FrontierCFast5_B7_Single118': 10,
 'FrontierCFast5_B7_Single119': 10,
 'FrontierCFast5_B7_Single120': 10,
 'FrontierCFast5_B7_Single121': 10,
 'FrontierCFast5_B8': 10,
 'FrontierCFast5_B8_Rows0': 20,
 'FrontierCFast5_B8_Rows1': 20,
 'FrontierCFast5_Sh': 9,
 'FrontierCFast5_Sh_0': 10,
 'FrontierCFast5_Sh_1': 0,
 'FrontierCFast5_Sh_2': 10,
 'FrontierCFast5_Sh_3': 11,
 'FrontierCFast5_Sh_4': 9,
 'FrontierCFast5_Sh_4_Tile0': 10,
 'FrontierCFast5_Sh_4_Tile12': 10,
 'FrontierCFast5_Sh_4_Tile18': 10,
 'FrontierCFast5_Sh_4_Tile24': 10,
 'FrontierCFast5_Sh_4_Tile30': 10,
 'FrontierCFast5_Sh_4_Tile6': 10,
 'FrontierCFast5_Sh_5': 9,
 'FrontierCFast5_Sh_5_Tile0': 10,
 'FrontierCFast5_Sh_5_Tile12': 10,
 'FrontierCFast5_Sh_5_Tile18': 10,
 'FrontierCFast5_Sh_5_Tile24': 10,
 'FrontierCFast5_Sh_5_Tile30': 10,
 'FrontierCFast5_Sh_5_Tile6': 10,
 'FrontierCLeftAssemble': 9,
 'FrontierCLeftMany': 8,
 'FrontierCausalTents': 8,
 'FrontierCheckFwd5_Code0': 13,
 'FrontierCheckFwd5_Code1': 14,
 'FrontierCheckFwd5_Code2': 14,
 'FrontierCheckFwd5_Code3': 16,
 'FrontierCheckFwd5_CodeOut': 10,
 'FrontierCheckFwd5_OutR': 21,
 'FrontierCheckFwd5_OutS': 21,
 'FrontierCheckFwd5_Part0': 12,
 'FrontierCheckFwd5_Part1': 12,
 'FrontierCheckFwd5_Part2': 12,
 'FrontierCheckFwd5_Part3': 12,
 'FrontierCheckFwd5_Part4': 11,
 'FrontierCheckFwd5_Part5': 11,
 'FrontierCheckFwd5_R0': 19,
 'FrontierCheckFwd5_R1': 20,
 'FrontierCheckFwd5_R2': 21,
 'FrontierCheckFwd5_R3': 21,
 'FrontierCheckFwd5_S0': 19,
 'FrontierCheckFwd5_S1': 20,
 'FrontierCheckFwd5_S2': 21,
 'FrontierCheckFwd5_S3': 21,
 'FrontierCheckLF5_0': 17,
 'FrontierCheckLF5_1': 25,
 'FrontierCheckLF5_2': 29,
 'FrontierCheckLF5_3': 38,
 'FrontierCheckLF5_4': 46,
 'FrontierCheckLF5_5': 45,
 'FrontierCheckLF5_6': 54,
 'FrontierCheckLF5_7': 47,
 'FrontierCheckLF5_8': 38,
 'FrontierCheckLF5_9': 58,
 'FrontierCheckPPT5_Y1': 21,
 'FrontierCheckPPT5_Y2': 26,
 'FrontierCheckPPT5_Y3': 32,
 'FrontierCheckPPT5_Y4': 36,
 'FrontierCheckPPT5_Y5': 36,
 'FrontierCheckPPT5_Z1': 22,
 'FrontierCheckPPT5_Z2': 28,
 'FrontierCheckPPT5_Z3': 35,
 'FrontierCheckPPT5_Z4': 39,
 'FrontierCheckPPT5_Z5': 39,
 'FrontierCheckVB5_1': 13,
 'FrontierCheckVB5_2': 23,
 'FrontierCheckVB5_3': 23,
 'FrontierCheckVB5_4': 24,
 'FrontierCheckVB5_5': 24,
 'FrontierClusters': 8,
 'FrontierCubeDilation': 8,
 'FrontierCubicBV': 8,
 'FrontierCubicKernels': 8,
 'FrontierDetectors': 9,
 'FrontierDistinctAssembly5': 8,
 'FrontierDistinctFinal5': 10,
 'FrontierExternalSymmetry': 8,
 'FrontierFamilies': 8,
 'FrontierFwd5CholPR': 9,
 'FrontierFwd5CholPRData': 9,
 'FrontierFwd5CholPR_S0': 16,
 'FrontierFwd5CholPR_S1': 15,
 'FrontierFwd5CholPR_S2': 13,
 'FrontierFwd5CholPR_S3': 13,
 'FrontierFwd5CholPR_S4': 13,
 'FrontierFwd5CholPR_S5': 10,
 'FrontierFwd5CholPR_S5_Dot': 11,
 'FrontierFwd5CholPR_S5_Guards': 10,
 'FrontierFwd5CholPR_S5_Guards_Core': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows0': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows1': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows2': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows3': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows4': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows5': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows6': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows7': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows8': 10,
 'FrontierFwd5CholPR_S5_Guards_Rows9': 10,
 'FrontierFwd5CholPR_S5_Transpose': 19,
 'FrontierFwd5CholPS': 9,
 'FrontierFwd5CholPSData': 9,
 'FrontierFwd5CholPS_S0': 15,
 'FrontierFwd5CholPS_S1': 13,
 'FrontierFwd5CholPS_S2': 13,
 'FrontierFwd5CholPS_S3': 13,
 'FrontierFwd5CholPS_S4': 13,
 'FrontierFwd5CholPS_S5': 10,
 'FrontierFwd5CholPS_S5_Dot': 11,
 'FrontierFwd5CholPS_S5_Guards': 10,
 'FrontierFwd5CholPS_S5_Guards_Core': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows0': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows1': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows2': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows3': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows4': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows5': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows6': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows7': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows8': 10,
 'FrontierFwd5CholPS_S5_Guards_Rows9': 10,
 'FrontierFwd5CholPS_S5_Transpose': 19,
 'FrontierFwd5CholQR1': 9,
 'FrontierFwd5CholQR1Data': 9,
 'FrontierFwd5CholQR1_S0': 15,
 'FrontierFwd5CholQR1_S1': 13,
 'FrontierFwd5CholQR1_S2': 13,
 'FrontierFwd5CholQR1_S3': 13,
 'FrontierFwd5CholQR1_S4': 13,
 'FrontierFwd5CholQR1_S5': 10,
 'FrontierFwd5CholQR1_S5_Dot': 11,
 'FrontierFwd5CholQR1_S5_Guards': 10,
 'FrontierFwd5CholQR1_S5_Guards_Core': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows0': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows1': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows2': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows3': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows4': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows5': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows6': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows7': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows8': 10,
 'FrontierFwd5CholQR1_S5_Guards_Rows9': 10,
 'FrontierFwd5CholQR1_S5_Transpose': 19,
 'FrontierFwd5CholQS1': 9,
 'FrontierFwd5CholQS1Data': 9,
 'FrontierFwd5CholQS1_S0': 16,
 'FrontierFwd5CholQS1_S1': 13,
 'FrontierFwd5CholQS1_S2': 13,
 'FrontierFwd5CholQS1_S3': 13,
 'FrontierFwd5CholQS1_S4': 13,
 'FrontierFwd5CholQS1_S5': 10,
 'FrontierFwd5CholQS1_S5_Dot': 11,
 'FrontierFwd5CholQS1_S5_Guards': 10,
 'FrontierFwd5CholQS1_S5_Guards_Core': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows0': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows1': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows2': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows3': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows4': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows5': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows6': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows7': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows8': 10,
 'FrontierFwd5CholQS1_S5_Guards_Rows9': 10,
 'FrontierFwd5CholQS1_S5_Transpose': 19,
 'FrontierFwd5Classes': 8,
 'FrontierFwd5Data': 8,
 'FrontierFwd5DataR': 26,
 'FrontierFwd5DataS': 26,
 'FrontierFwd5DataTot': 25,
 'FrontierFwd5Lfwd': 8,
 'FrontierFwd5LfwdR': 27,
 'FrontierFwd5LfwdS': 27,
 'FrontierFwd5Plans': 9,
 'FrontierGFast': 14,
 'FrontierGFastPascal': 9,
 'FrontierGFastStencil': 9,
 'FrontierGFastStencils': 3,
 'FrontierGenericJoin': 8,
 'FrontierGramAlgebra': 2,
 'FrontierGramCollect': 2,
 'FrontierGramNormal': 2,
 'FrontierGramProfileRows': 9,
 'FrontierHatWords': 8,
 'FrontierHomogeneousWords': 8,
 'FrontierHomogeneousWords4': 8,
 'FrontierIntAssembly': 8,
 'FrontierIntBridge': 8,
 'FrontierLetterBV': 8,
 'FrontierLocWords': 8,
 'FrontierLocalizer': 8,
 'FrontierLocalizerEntries': 8,
 'FrontierMarkedRadial': 8,
 'FrontierMarkedTrace': 9,
 'FrontierMaskIntegral': 8,
 'FrontierMixedAt': 9,
 'FrontierMixedTable': 8,
 'FrontierOFast4': 16,
 'FrontierOrder': 8,
 'FrontierOrdinary': 8,
 'FrontierOrdinary4': 8,
 'FrontierParametricPrices': 8,
 'FrontierPhysicalKernels': 8,
 'FrontierPriceAssembly5': 8,
 'FrontierPriceC5': 12,
 'FrontierPriceC5Frob': 12,
 'FrontierPriceCheckY5': 61,
 'FrontierPriceCheckZ5': 64,
 'FrontierPriceFwd5': 9,
 'FrontierPriceG5': 9,
 'FrontierPriceG5Frob': 50,
 'FrontierPriceGram5': 34,
 'FrontierPriceGramData5': 12,
 'FrontierPriceLF4': 12,
 'FrontierPriceLinNM5': 47,
 'FrontierPriceLinY5': 41,
 'FrontierPriceLinZ5': 31,
 'FrontierPriceO5': 16,
 'FrontierPricePPT4': 11,
 'FrontierPricePositivity5': 14,
 'FrontierPricePositivity5_Checked': 10,
 'FrontierPricePositivity5_Core': 10,
 'FrontierPricePositivity5_Rows0': 10,
 'FrontierPricePositivity5_Rows1': 10,
 'FrontierPricePositivity5_Rows2': 10,
 'FrontierPricePositivity5_Rows3': 10,
 'FrontierPricePositivity5_Rows4': 10,
 'FrontierPricePositivity5_Rows5': 10,
 'FrontierPricePositivity5_Rows6': 10,
 'FrontierPricePositivity5_Rows7': 10,
 'FrontierPricePositivity5_Rows8': 10,
 'FrontierPricePositivity5_Rows9': 10,
 'FrontierPricePositivity5_Transpose': 19,
 'FrontierPriceRP5': 34,
 'FrontierPriceShort5': 9,
 'FrontierPriceTrialM5': 10,
 'FrontierPriceTrialN5': 10,
 'FrontierPriceTrialRP5': 10,
 'FrontierPriceTrialY5': 10,
 'FrontierPriceTrialZ5': 10,
 'FrontierPriceVB4': 11,
 'FrontierPriceVM5': 9,
 'FrontierPriceVM5Data': 9,
 'FrontierPriceVM5Tile0': 9,
 'FrontierPriceVM5Tile10': 9,
 'FrontierPriceVM5Tile100': 10,
 'FrontierPriceVM5Tile105': 10,
 'FrontierPriceVM5Tile110': 10,
 'FrontierPriceVM5Tile115': 10,
 'FrontierPriceVM5Tile120': 10,
 'FrontierPriceVM5Tile125': 10,
 'FrontierPriceVM5Tile130': 10,
 'FrontierPriceVM5Tile135': 10,
 'FrontierPriceVM5Tile140': 10,
 'FrontierPriceVM5Tile145': 10,
 'FrontierPriceVM5Tile15': 9,
 'FrontierPriceVM5Tile20': 9,
 'FrontierPriceVM5Tile25': 9,
 'FrontierPriceVM5Tile30': 9,
 'FrontierPriceVM5Tile35': 9,
 'FrontierPriceVM5Tile40': 10,
 'FrontierPriceVM5Tile45': 10,
 'FrontierPriceVM5Tile5': 9,
 'FrontierPriceVM5Tile50': 10,
 'FrontierPriceVM5Tile55': 10,
 'FrontierPriceVM5Tile60': 10,
 'FrontierPriceVM5Tile65': 10,
 'FrontierPriceVM5Tile70': 10,
 'FrontierPriceVM5Tile75': 10,
 'FrontierPriceVM5Tile80': 10,
 'FrontierPriceVM5Tile85': 10,
 'FrontierPriceVM5Tile90': 10,
 'FrontierPriceVM5Tile95': 10,
 'FrontierPriceVM5Tiles': 9,
 'FrontierPriceVM5TransposeTiles': 9,
 'FrontierPriceVM5_D0': 12,
 'FrontierPriceVM5_D1': 12,
 'FrontierPriceVM5_D2': 12,
 'FrontierPriceVM5_P0': 12,
 'FrontierPriceVM5_P1': 10,
 'FrontierPriceVM5_P2': 10,
 'FrontierPriceVM5_P3': 11,
 'FrontierPriceVM5_P4': 10,
 'FrontierProjection': 8,
 'FrontierQuarticBV': 8,
 'FrontierQuarticKernels': 8,
 'FrontierScalar': 8,
 'FrontierShort5ExactSums': 39,
 'FrontierShort5Grade1': 24,
 'FrontierShort5Grade2': 24,
 'FrontierShort5Grade3': 25,
 'FrontierShort5Grade4': 28,
 'FrontierShort5Sum': 10,
 'FrontierShortBridge5': 11,
 'FrontierShortMixedProof5': 10,
 'FrontierSimpleFinal5': 10,
 'FrontierSplitPrice': 8,
 'FrontierSubsetJoin': 8,
 'FrontierSubsetSymbols': 8,
 'FrontierSupports': 8,
 'FrontierTensor': 8,
 'FrontierTermValue': 8,
 'FrontierTerms': 8,
 'FrontierTranslatedPower': 8,
 'FrontierTruncPacked4': 9,
 'FrontierUnsignedWord': 8,
 'FrontierWindows': 8,
 'FrontierWordIndex': 8,
 'FrontierWordLookup': 8,
 'FrontierWords': 8,
 'GramActualMaskedSS': 8,
 'GramActualSSReplacement': 8,
 'GramActualShapeError': 8,
 'GramActualShapeLimit': 8,
 'GramAxisIntegral': 8,
 'GramBaseFactors': 8,
 'GramBetaPhysical': 8,
 'GramBoardAgreement': 9,
 'GramBoxAxes': 8,
 'GramBoxSplit': 8,
 'GramBudgetCanonical': 8,
 'GramBudgetLayout': 8,
 'GramBudgetOrder': 8,
 'GramBudgetSplit': 8,
 'GramCauchyFactors': 8,
 'GramCellTerms': 8,
 'GramCircleDominated': 8,
 'GramCompactIntegral': 8,
 'GramCompactSeries': 8,
 'GramComplexCross': 8,
 'GramContinuousRays': 8,
 'GramContinuumNodes': 8,
 'GramContourDensity': 8,
 'GramContourFactors': 8,
 'GramConvolutionPoles': 8,
 'GramCoordinatePattern': 8,
 'GramCoprimeInverse': 8,
 'GramCrossContinuity': 8,
 'GramCrossDiagonal': 8,
 'GramCubicContour': 8,
 'GramCubicRayAlgebra': 8,
 'GramCubicRayLimit': 8,
 'GramDensityBound': 8,
 'GramDetectorMoment': 8,
 'GramDiagonalMoment': 8,
 'GramDirichletRays': 8,
 'GramElementaryJets': 8,
 'GramEndpointDilation': 8,
 'GramEndpointJets': 8,
 'GramExplicitShapes': 8,
 'GramExponentialRays': 8,
 'GramFreePrimePeel': 8,
 'GramFreshMask': 8,
 'GramGammaBracket': 8,
 'GramGammaCoefficientDirect': 8,
 'GramGammaFourNodes': 8,
 'GramGammaInSS': 8,
 'GramGammaLaw': 8,
 'GramGammaLogKernel': 8,
 'GramGammaMainLimit': 8,
 'GramGammaMoments': 8,
 'GramGammaNativeNodes': 8,
 'GramGammaRayLimit': 8,
 'GramGammaReduction': 8,
 'GramGammaScaling': 8,
 'GramGroupedAssignments': 8,
 'GramGroupedAxes': 8,
 'GramGroupedBeta': 8,
 'GramHeightMarkTransfer': 8,
 'GramIncidenceEuler': 8,
 'GramIncidencePartition': 8,
 'GramInnerShiftRays': 8,
 'GramJetAllocations': 8,
 'GramJointFinite': 8,
 'GramLCMPeel': 8,
 'GramLabelShape': 8,
 'GramLabelStability': 8,
 'GramLocalCauchy': 8,
 'GramMarkCoordinates': 8,
 'GramMarkError': 8,
 'GramMarkOperator': 8,
 'GramMarkPhaseBound': 8,
 'GramMarkedCoprimeAsymptotic': 8,
 'GramMarkedProductError': 8,
 'GramMarkedProfileSize': 8,
 'GramMaskSites': 8,
 'GramMaskedAverage': 8,
 'GramMatchingModel': 8,
 'GramMatchingTransfer': 8,
 'GramMellinFinite': 8,
 'GramMellinPhysical': 8,
 'GramMellinTransport': 8,
 'GramMidpointContour': 8,
 'GramNativeCellEval': 8,
 'GramNativeNodeLists': 8,
 'GramNativePrimeFactors': 8,
 'GramNativeRayPrices': 8,
 'GramNativeResidues': 8,
 'GramNativeSeries': 8,
 'GramNativeShapeSum': 8,
 'GramOuterCollisions': 8,
 'GramOuterDivisors': 8,
 'GramOuterMask': 8,
 'GramPairAssignments': 8,
 'GramPatternCodes': 8,
 'GramPatternEvaluation': 8,
 'GramPatternMatch': 8,
 'GramPhysicalBetaAtom': 8,
 'GramPhysicalCoefficient': 8,
 'GramPhysicalDilation': 8,
 'GramPhysicalLocalBound': 8,
 'GramPhysicalLocalLimit': 8,
 'GramPhysicalMarks': 8,
 'GramPhysicalMertens': 8,
 'GramPhysicalOuterIntegral': 8,
 'GramPhysicalPolar': 8,
 'GramPhysicalPoleKernel': 8,
 'GramPhysicalPrimeFactors': 8,
 'GramPhysicalPrimeSum': 8,
 'GramPhysicalPulse': 8,
 'GramPhysicalRayNodes': 8,
 'GramPhysicalResidues': 8,
 'GramPhysicalSquare': 8,
 'GramPhysicalTransfer': 8,
 'GramPhysicalTupleCoords': 8,
 'GramPhysicalTupleSum': 8,
 'GramPhysicalUnitRays': 8,
 'GramPoleProfiles': 8,
 'GramPoleShapeFields': 8,
 'GramPriceTranspose': 8,
 'GramPrimeBoundary': 8,
 'GramPrimeLocalLimit': 8,
 'GramPrimeMainLimit': 8,
 'GramPrimeNormalization': 8,
 'GramPrimeRayCharges': 8,
 'GramPrimeReduction': 8,
 'GramProfileJoint': 8,
 'GramProfilePlacement': 8,
 'GramPublicDirichlet': 8,
 'GramPublicMonomial': 8,
 'GramPulseFactorization': 8,
 'GramPulseProductError': 8,
 'GramRHCrossLimit': 8,
 'GramRationalEndpoint': 8,
 'GramRationalRays': 8,
 'GramRayTermSums': 8,
 'GramResidualFactor': 8,
 'GramSeriesAllocations': 8,
 'GramSeriesEvaluation': 8,
 'GramShapeCoefficient': 8,
 'GramShapeLimit': 8,
 'GramShapeMass': 8,
 'GramShapeMertens': 8,
 'GramShiftSeries': 8,
 'GramSiteSeries': 8,
 'GramSquareCauchy': 8,
 'GramSquareDominated': 8,
 'GramSquareScaling': 8,
 'GramSummedBoundary': 8,
 'GramSummedQQ': 8,
 'GramTauMain': 8,
 'GramTaylorCells': 8,
 'GramTraceArithmetic': 8,
 'GramTupleCollision': 8,
 'GramTupleCoordinates': 8,
 'GramTupleCutoff': 8,
 'GramTupleEulerProduct': 8,
 'GramTupleEulerSum': 8,
 'GramTuplePeel': 8,
 'GramTwoShiftAverage': 8,
 'GramUniformCross': 8,
 'GramUniversalValue': 8,
 'GramWeightedTrace': 8,
 'JointCharacteristicMass': 8,
 'JointConjugateCharge': 8,
 'JointFrameCharge': 8,
 'JointFreeFrobenius': 8,
 'JointFreeSPrice': 8,
 'JointGuardInput': 8,
 'JointHouseBudget': 8,
 'JointIntervalPrice': 8,
 'JointMarginalMoments': 8,
 'JointMomentWindows': 8,
 'JointPackedInner': 8,
 'JointSmoothStrata': 8,
 'JointSpectralCharge': 8,
 'JointSquaredTrace': 8,
 'JointStratumCompact': 8,
 'JointStratumForms': 8,
 'JointStratumSandwich': 8,
 'JointStratumWindows': 8,
 'JointTracePerturb': 8,
 'LocalisedPublic': 8,
 'M40Clipped': 8,
 'M40Enlargement': 1,
 'M40FullTable': 8,
 'M40Mixed': 8,
 'M40Ordinary': 8,
 'M40Structural': 1,
 'M40StructuralMaps': 8,
 'MarkedBoundedPhysical': 8,
 'MarkedCoefficientBridge': 4,
 'MarkedGramKernel': 2,
 'MarkedLabel': 4,
 'MarkedMixedTraceTransport': 8,
 'MarkedPrimeSplitting': 2,
 'MarkedRieszBeta': 8,
 'MarkedRieszFractions': 8,
 'MarkedRieszGram': 8,
 'MarkedRieszSupport': 8,
 'MarkedShapeProof': 8,
 'MarkedTraceTransport': 8,
 'MixedBetaIntegral': 8,
 'MixedBoxAssembly': 8,
 'MixedBoxVariation': 8,
 'MixedClippedActualWords': 8,
 'MixedExternalForms': 8,
 'MixedFiniteTuples': 8,
 'MixedFreeRadialPower': 8,
 'MixedLetterVariance': 8,
 'MixedLocalizer': 9,
 'MixedMarkAllocation': 8,
 'MixedMarkedKernelFormula': 8,
 'MixedMarkedLimit': 8,
 'MixedMarkedNativeBoxes': 8,
 'MixedMarkedOrthant': 8,
 'MixedMarkedScalar': 8,
 'MixedMarkedUnitSlices': 8,
 'MixedMarkedUnitTable': 8,
 'MixedMarkedWord': 8,
 'MixedMarkedWordTable': 8,
 'MixedNativeKernels': 8,
 'MixedPairDilation': 8,
 'MixedPartLift': 8,
 'MixedPhysicalBin': 8,
 'MixedPhysicalCells': 8,
 'MixedPhysicalLimit': 8,
 'MixedPhysicalOneCorner': 8,
 'MixedPhysicalPairBin': 8,
 'MixedPhysicalPairCorner': 8,
 'MixedPhysicalPairTable': 8,
 'MixedPhysicalPairTrunc': 8,
 'MixedPhysicalSingle': 8,
 'MixedPhysicalTwoCorner': 8,
 'MixedPhysicalUnit': 8,
 'MixedPhysicalWords': 8,
 'MixedPrimeWeights': 4,
 'MixedRectangleFunctional': 8,
 'MixedRectangleTriangle': 8,
 'MixedSharpNative': 8,
 'MixedSideRows': 8,
 'MixedSliceVariation': 8,
 'MixedSymmetricBox': 8,
 'MixedWitnessIndices': 9,
 'MixedWitnessRH': 8,
 'MultiGradeBEN': 8,
 'NonHermitianRegrouping': 8,
 'OrdinaryActualTable': 8,
 'OrdinaryConcretePairings': 8,
 'OrdinaryHomogeneousPair': 8,
 'OrdinaryScalarLetters': 8,
 'PackedRowSound': 8,
 'PositivePartialTranspose': 8,
 'ProbeFast1': 10,
 'ProceduralCholesky': 8,
 'ProceduralCholeskyBounds': 8,
 'ProjectionBernsteinRows': 8,
 'ProjectionGramLink': 9,
 'ProjectionMomentRows': 8,
 'ProjectionPhysicalTrial': 14,
 'ProjectionRationalInverse': 8,
 'ProjectionSelectedWitness': 8,
 'ProjectionUnmaskedPrice': 8,
 'PublicFoundations': 8,
 'PublicLayer000': 8,
 'PublicLayer001': 9,
 'PublicLayer002': 8,
 'PublicLayer003': 8,
 'PublicLayer004': 9,
 'PublicLayer005': 9,
 'PublicLayer006': 9,
 'PublicLayer007': 9,
 'PublicLayer008': 9,
 'PublicLayer009': 9,
 'PublicLayer010': 9,
 'PublicLayer011': 8,
 'PublicLayer012': 8,
 'PublicLayer013': 9,
 'PublicLayer014': 9,
 'PublicLayer015': 9,
 'PublicLayer016': 9,
 'PublicLayer017': 9,
 'PublicLayer018': 9,
 'PublicLayer019': 9,
 'PublicLayer020': 8,
 'PublicLayer021': 9,
 'PublicLayer022': 8,
 'PublicLayer023': 9,
 'PublicLayer024': 8,
 'PublicLayer025': 8,
 'PublicLayer026': 9,
 'PublicLayer027': 9,
 'PublicLayer028': 9,
 'PublicLayer029': 9,
 'PublicLayer030': 9,
 'PublicLayer031': 9,
 'PublicLayer032': 9,
 'PublicLayer033': 9,
 'PublicLayer034': 9,
 'PublicLayer035': 9,
 'PublicLayer036': 9,
 'PublicLayer037': 8,
 'PublicLayer038': 8,
 'PublicLayer039': 9,
 'PublicLayer040': 8,
 'PublicLayer041': 9,
 'PublicLayer042': 9,
 'PublicLayer043': 9,
 'PublicLayer044': 9,
 'PublicLayer045': 9,
 'PublicLayer046': 9,
 'ReflectedOrthant': 8,
 'ReflectedRadial': 8,
 'ReleaseArrayProducts': 8,
 'ReleaseDominant': 8,
 'RitzInteger': 8,
 'RitzPacked': 8,
 'RitzPackedSound': 8,
 'RitzRoundingSound': 8,
 'SharedDistinctWindows': 8,
 'SharedSimpleWindows': 8,
 'SharedSmoothWindowBridge': 8,
 'ShortCollisionSq': 8,
 'ShortDetectors': 8,
 'ShortFirstMoment': 8,
 'ShortForwardKernel': 8,
 'ShortForwardReduction': 8,
 'ShortForwardWords': 8,
 'ShortMainBound': 8,
 'ShortMainLimit': 8,
 'ShortMainTerm': 8,
 'ShortMixedBound': 8,
 'ShortMixedIdentity': 8,
 'ShortMixedLimit': 8,
 'ShortMixedMain': 8,
 'ShortMixedSquarefree': 8,
 'ShortMixedSums': 8,
 'ShortMixedTendsto': 8,
 'ShortMixedWords': 8,
 'ShortPptDet': 8,
 'ShortPrimeSums': 8,
 'ShortProduct': 8,
 'ShortSecondMomentBound': 8,
 'ShortSquarefree': 8,
 'ShortTiny': 8,
 'ShortTripleAssembly': 8,
 'ShortTripleLetters': 8,
 'ShortTriplePrimes': 8,
 'ShortTripleValue': 8}
DEFAULT_GIB = 8
MEMORY_OVERRIDES = json.loads(os.environ.get("MEMORY_GIB_OVERRIDES", "{}"))
if not isinstance(MEMORY_OVERRIDES, dict) or any(
        isinstance(v, bool) or not isinstance(v, (int, float)) or not math.isfinite(v) or v <= 0
        for v in MEMORY_OVERRIDES.values()):
    parser.error("MEMORY_GIB_OVERRIDES must be a JSON mapping from module patterns to positive GiB")

spec = json.loads((ROOT / 'modules.json').read_text())
mods = {r['module']: r for r in spec['modules']}
deps = {m: [i for i in r['imports'] if i in mods] for m, r in mods.items()}
TARGET = ONLY or 'FrontierDistinctFinal5'
if TARGET not in mods:
    sys.exit(f'unknown module {TARGET}')
keep, stack = set(), [TARGET]
while stack:
    m = stack.pop()
    if m not in keep:
        keep.add(m)
        stack.extend(deps[m])
mods = {m: r for m, r in mods.items() if m in keep}
deps = {m: deps[m] for m in mods}
users = {m: [] for m in mods}
for m, ds in deps.items():
    for d in ds:
        users[d].append(m)

# Transitive downstream weight so critical-path blockers always launch first
desc_memo = {}
def desc_count(m):
    if m not in desc_memo:
        seen, st = set(), list(users[m])
        while st:
            u = st.pop()
            if u not in seen:
                seen.add(u); st.extend(users[u])
        desc_memo[m] = len(seen)
    return desc_memo[m]
for _m in mods:
    desc_count(_m)

order = list(TopologicalSorter(deps).static_order())
def reserve_gib(module):
    if module in MEMORY_OVERRIDES:
        return MEMORY_OVERRIDES[module]
    for pattern, amount in MEMORY_OVERRIDES.items():
        if fnmatch.fnmatchcase(module, pattern):
            return amount
    # Mixed/PPT 12/21 witnesses have at most 1,474 columns; measured LF3 exceeded 36 GiB.
    if module.startswith("DistinctCheckEx") and not module.endswith("_VB"):
        return max(40, HEAVY.get(module, 0))
    if re.fullmatch(r"DistinctCheckOptZ\d+_LF3", module):
        return max(41, HEAVY.get(module, 0))
    if module.startswith("DistinctLin") and module.endswith(("_SymK", "_SymM1")):
        return max(20, HEAVY.get(module, 0))
    if module.startswith("DistinctLin") and "_Rows" in module:
        return max(14, HEAVY.get(module, 0))
    if module.startswith("DistinctPos_") and module.endswith("_Transpose"):
        return max(20, HEAVY.get(module, 0))
    if module.startswith("Distinct") and (
            "_Rows" in module or "_Guards" in module or module.startswith(("DistinctLin", "DistinctAffine"))):
        return max(16, HEAVY.get(module, 0))
    if module.startswith("DistinctBankCheck_"):
        return max(40, HEAVY.get(module, 0))
    parent = module
    while parent not in HEAVY and "_" in parent:
        parent = parent.rsplit("_", 1)[0]
    return max(DEFAULT_GIB, HEAVY.get(parent, 0))

if options.dry_run:
    print(f"{len(order)} modules, topological order: " + " ".join(order))
    sys.exit(0)

runtime_paths = [RUNTIME / "interface", RUNTIME / "compat"]
runtime_paths += sorted(p for p in (RUNTIME / "deps").iterdir() if p.is_dir())
runtime_paths += [PREFIX / "lib" / "lean"]
cache = BuildCache(ROOT, BUILD, LEAN, runtime_paths)
LEAN_PATH = os.pathsep.join(map(str, [cache.view, *runtime_paths]))
ENV = {**os.environ, "LEAN_PATH": LEAN_PATH, "PATH": f"{PREFIX / 'bin'}:{os.environ.get('PATH', '')}"}
NOTES.mkdir(exist_ok=True)
def stamp():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

def mem_avail_gib():
    available = mem_field_gib("MemAvailable:")
    limit = cgroup_gib("memory.max")
    if math.isfinite(limit):
        available = min(available, limit - cgroup_gib("memory.current"))
    return available

def path_of(m, ext):
    return m.replace('.', '/') + ext

candidate = "ChallengeDeps.CandidateSpec"
candidate_source = ROOT / "CandidateSpec.lean"
candidate_sha = digest(candidate_source)
if candidate_sha != cache.manifest["candidate_source_sha256"]:
    sys.exit("CandidateSpec.lean differs from the pinned proof input")
source_shas = {}
for module in order:
    sha = digest(SRC / path_of(module, ".lean"))
    if sha != mods[module]["sha256"]:
        sys.exit(f"Source SHA-256 mismatch for {module}")
    source_shas[module] = sha
candidate_imports = ["Init", "LegacyFinsetSyntax", "ChallengeDeps", "Main"]
candidate_ok = cache.restore(candidate, candidate_sha, candidate_imports, mods)
if not candidate_ok and not (options.prepare_only or options.audit_only):
    need = reserve_gib("ChallengeDeps.CandidateSpec")
    if need > EFFECTIVE_CAP or need + MIN_FREE_GIB > mem_avail_gib():
        sys.exit(f"CandidateSpec needs {need} GiB plus {MIN_FREE_GIB:g} GiB reserve")
    out = cache.view / artifact(candidate)
    out.parent.mkdir(parents=True, exist_ok=True)
    with (NOTES / "CandidateSpec.txt").open("w") as note:
        proc = subprocess.run([str(LEAN), f"-j{min(16, CPU_COUNT)}", "-o", str(out), str(candidate_source)],
                              cwd=ROOT, env=ENV, stdout=note, stderr=subprocess.STDOUT)
    if proc.returncode:
        sys.exit(f"CandidateSpec failed; see {NOTES / 'CandidateSpec.txt'}")
    cache.finish(candidate)
    candidate_ok = True

def audit():
    """Compile AxiomAudit.lean against the finished build and check the reported axioms."""
    out = subprocess.run([str(LEAN), f'-j{min(16, CPU_COUNT)}', str(ROOT / 'AxiomAudit.lean')], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, cwd=str(ROOT), env=ENV, text=True)
    (ROOT / 'axioms.txt').write_text(out.stdout)
    lines = [ln for ln in out.stdout.splitlines() if 'depends on axioms' in ln]
    expected = {"FrontierDistinctFinal5.distinctWindows5_" + suffix
                for suffix in ("6d", "10d", "exact", "V0_exact")}
    reports = [re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line.strip()) for line in lines]
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    good = (out.returncode == 0 and len(reports) == len(expected) and all(reports)
            and {m.group(1) for m in reports} == expected
            and all(set(m.group(2).split(", ")) == allowed for m in reports))
    print(out.stdout, end='')
    print('AXIOM AUDIT', 'PASSED' if good else 'FAILED', flush=True)
    return good

if not TIME.is_file() or not LEAN.is_file():
    sys.exit(f'required: GNU time at {TIME} and the Lean compiler at {LEAN}')

state = {m: 'pending' for m in mods}
running = {}   # module -> (process, start time, start stamp, reserved GiB, note_handle)
done_count = failed = skipped = 0

def ready(m):
    return state[m] == 'pending' and all(state[d] == 'ok' for d in deps[m])

def skip_dependents(m):
    global skipped
    stack = list(users[m])
    while stack:
        u = stack.pop()
        if state[u] == 'pending':
            state[u] = 'skipped'; skipped += 1
            stack.extend(users[u])

for m in order:
    implicit = ["Init"] if "Init" not in mods[m]["imports"] else []
    imports = implicit + mods[m]["imports"]
    if all(d in cache.identity for d in deps[m]) and (candidate_ok or candidate not in imports):
        if cache.restore(m, source_shas[m], imports, mods):
            state[m] = "ok"
            done_count += 1

pending = [m for m in order if state[m] == "pending"]
plan = {"target": TARGET, "lean_commit": cache.commit, "candidate_ready": candidate_ok,
        "total": len(order), "ready": done_count, "pending": pending, "object_origin": cache.origin.copy()}
over_budget = {m: reserve_gib(m) for m in pending if reserve_gib(m) > EFFECTIVE_CAP}
plan.update({"effective_capacity_gib": EFFECTIVE_CAP, "over_budget": over_budget})
write_json(ROOT / "build-plan.json", plan)
print(f"Prepared {done_count}/{len(order)} validated modules for {TARGET}; {len(pending)} to compile", flush=True)
if options.prepare_only:
    sys.exit(0)
if options.audit_only:
    if pending or not candidate_ok:
        sys.exit("Audit requires the complete validated module closure; see build-plan.json")
    sys.exit(0 if audit() else 1)
if over_budget:
    sys.exit(f"Pending modules exceed the {EFFECTIVE_CAP:.1f} GiB budget: {over_budget}. See build-plan.json")
results = open(ROOT / 'build-table.tsv', 'a')
while True:
    for m, (p, t0, s0, gib, nh) in list(running.items()):
        rc = p.poll()
        if rc is None:
            continue
        nh.close()
        wall = time.monotonic() - t0
        note = (NOTES / (m + '.txt')).read_text(errors='replace')
        peak = next((ln.split()[3] for ln in reversed(note.splitlines()) if ln.startswith('wall_seconds')), '0')
        results.write(f'{m}\t{s0}\t{stamp()}\t{wall:.1f}\t{peak}\t{rc}\n'); results.flush()
        del running[m]
        if rc == 0:
            cache.finish(m)
            state[m] = 'ok'; done_count += 1
        else:
            state[m] = 'failed'; failed += 1; skip_dependents(m)
            print(f'FAILED {m} exit code {rc}', flush=True)
    ready_list = sorted((x for x in mods if ready(x)), key=lambda x: (-desc_memo[x], -reserve_gib(x)))
    reserved = sum(g for (_, _, _, g, _) in running.values())
    wave = max(1, min(MAX_JOBS, len(running) + len(ready_list)))
    j_threads = max(2, min(32, CPU_COUNT // wave))
    for m in ready_list:
        if len(running) >= MAX_JOBS:
            break
        need = reserve_gib(m)
        if mem_avail_gib() - need < MIN_FREE_GIB or reserved + need > EFFECTIVE_CAP:
            continue
        imports = mods[m]["imports"]
        cache.input_key(m, source_shas[m], list(dict.fromkeys(["Init", *imports])), mods)
        out = cache.view / artifact(m)
        out.parent.mkdir(parents=True, exist_ok=True)
        if m.startswith(('DistinctBankPack_', 'DistinctChol_', 'DistinctVM1', 'DistinctPos_', 'DistinctLin', 'FrontierFwd5Chol', 'FrontierPriceVM5_', 'FrontierCFast5_', 'FrontierPricePositivity5', 'FrontierPriceCheckY5', 'FrontierPriceCheckZ5')):
            mj = 1
        elif m.startswith(('FrontierCheck', 'FrontierPriceLin', 'FrontierFwd5Lfwd', 'DistinctCheck')):
            mj = min(2, j_threads)
        elif m in ('FrontierPriceGram5', 'FrontierPriceRP5') or m.startswith('FrontierShort5Grade'):
            mj = min(8, max(4, j_threads))
        else:
            mj = j_threads
        jobs = f'-j{mj}'
        cmd = [str(TIME), '-f', 'wall_seconds %e peak_KiB %M', str(LEAN), jobs,
               '-o', str(out), str(SRC / path_of(m, '.lean'))]
        nh = open(NOTES / (m + '.txt'), 'w')
        p = subprocess.Popen(cmd, stdout=nh, stderr=subprocess.STDOUT, cwd=str(ROOT), env=ENV)
        running[m] = (p, time.monotonic(), stamp(), need, nh); reserved += need; state[m] = 'running'
    if not running:
        remaining_ready = [m for m in mods if ready(m)]
        if remaining_ready:
            m = min(remaining_ready, key=reserve_gib)
            sys.exit(f"Insufficient available memory to start {m}: needs {reserve_gib(m)} GiB "
                     f"plus {MIN_FREE_GIB:g} GiB reserve, {mem_avail_gib():.1f} GiB currently available. "
                     "Completed modules have been saved.")
        break
    time.sleep(0.2)

results.close()
pending = [m for m, s in state.items() if s == 'pending']
summary = f'{stamp()} ok={done_count} failed={failed} skipped={skipped} pending={len(pending)} total={len(mods)}\n'
summary += 'FAILED: ' + ' '.join(m for m, s in state.items() if s == 'failed') + '\n'
(ROOT / 'BUILD_SUMMARY.txt').write_text(summary)
print(summary, flush=True)
complete = failed == 0 and not pending and skipped == 0
if complete and ONLY is None:
    complete = audit()
sys.exit(0 if complete else 1)
