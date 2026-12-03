#!/usr/bin/env python3
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
# SPDX-License-Identifier: Apache-2.0
"""Modular build of the Lean proof that, under the Riemann hypothesis, at least 71.50076642864270% of the
zeros of the Riemann zeta function are simple.

The script compiles CandidateSpec.lean and then every module listed in modules.json, in dependency order, each
with its own Lean process. Independent modules run in parallel across all available CPUs and are admitted by
critical-path priority and available memory. After a complete build it compiles AxiomAudit.lean, which prints
the axioms of the final theorems. The script sets no time limit.

Usage:
    LEAN_PREFIX=<Lean 4.35.0 toolchain> LEAN_RUNTIME=<verifier runtime> \
        python3 build_modules.py ROOT [--dry-run] [--only MODULE] [--audit-only]
"""
import json, os, shutil, subprocess, sys, time
from datetime import datetime, timezone
from pathlib import Path

args = [a for a in sys.argv[1:] if not a.startswith('--')]
flags = [a for a in sys.argv[1:] if a.startswith('--')]
if '--only' in sys.argv:
    ONLY = sys.argv[sys.argv.index('--only') + 1]
    args.remove(ONLY)
else:
    ONLY = None
if len(args) != 1 or 'LEAN_PREFIX' not in os.environ or 'LEAN_RUNTIME' not in os.environ:
    sys.exit(__doc__)
ROOT = Path(args[0]).resolve()
DRY = '--dry-run' in flags
AUDIT_ONLY = '--audit-only' in flags
PREFIX = Path(os.environ['LEAN_PREFIX']).resolve()
RUNTIME = Path(os.environ['LEAN_RUNTIME']).resolve()
TIME = Path(os.sep, 'usr', 'bin', 'time')
MEMINFO = Path(os.sep, 'proc', 'meminfo')
LEAN = PREFIX / 'bin' / 'lean'
SRC, BUILD = ROOT / 'src', ROOT / 'build'
NOTES = BUILD / 'transcripts'
CPU_COUNT = os.cpu_count() or 64

def mem_field_gib(field):
    if MEMINFO.is_file():
        for ln in open(MEMINFO):
            if ln.startswith(field):
                return int(ln.split()[1]) / 1048576
    return 64.0

MAX_JOBS = int(os.environ.get('MAX_JOBS', str(CPU_COUNT)))
RESERVE_CAP = float(os.environ.get('RESERVE_CAP', f'{max(24.0, mem_field_gib("MemTotal:") - 12.0):.1f}'))
MIN_FREE_GIB = float(os.environ.get('MIN_FREE_GIB', '10.0'))

HEAVY = {'FrontierShort5ExactSums': 38, 'FrontierPriceVM5': 6, 'FrontierPriceVM5Data': 8, 'FrontierFwd5CholPR': 6, 'FrontierFwd5CholQR1': 6, 'FrontierFwd5CholPS': 6, 'FrontierFwd5CholQS1': 6, 'FrontierPriceGramData5': 12, 'FrontierPriceGram5': 34, 'FrontierPriceRP5': 34, 'FrontierPricePositivity5': 14, 'FrontierOFast4': 15, 'FrontierGFast': 14, 'FrontierCFast5': 6, 'FrontierCFast5Data': 7, 'FrontierCFast5_Sh': 7, 'FrontierCheckLF5_0': 16, 'FrontierCheckLF5_1': 22, 'FrontierCheckLF5_2': 24, 'FrontierCheckLF5_3': 38, 'FrontierCheckLF5_4': 38, 'FrontierCheckLF5_5': 38, 'FrontierCheckLF5_6': 38, 'FrontierCheckLF5_7': 38, 'FrontierCheckLF5_8': 38, 'FrontierCheckLF5_9': 48, 'FrontierPriceLF4': 12, 'FrontierPriceVB4': 11, 'FrontierPricePPT4': 11, 'FrontierPriceCheckY5': 14, 'FrontierPriceCheckZ5': 14, 'FrontierFwd5DataR': 25, 'FrontierFwd5DataS': 25, 'FrontierFwd5DataTot': 23, 'FrontierFwd5Plans': 6, 'FrontierFwd5LfwdR': 16, 'FrontierFwd5LfwdS': 16, 'FrontierFwd5Lfwd': 5, 'FrontierFwd5Classes': 5, 'FrontierPriceTrialY5': 10, 'FrontierPriceTrialZ5': 10, 'FrontierPriceTrialRP5': 10, 'FrontierPriceTrialN5': 10, 'FrontierPriceTrialM5': 10, 'FrontierPriceLinZ5': 22, 'FrontierPriceLinY5': 22, 'FrontierPriceLinNM5': 45, 'FrontierPriceO5': 16, 'FrontierPriceC5': 12, 'FrontierShort5Grade1': 24, 'FrontierShort5Grade2': 24, 'FrontierShort5Grade3': 24, 'FrontierShort5Grade4': 24, 'FrontierShort5Sum': 10, 'FrontierShortBridge5': 11, 'FrontierSimpleFinal5': 10, 'ProjectionPhysicalTrial': 13, 'Frontier580Right4': 12, 'Frontier580WordIndex': 10, 'Frontier580Marks': 10, 'Frontier318Data': 10, 'FrontierCheckVB5_1': 13, 'FrontierCheckPPT5_Y1': 20, 'FrontierCheckPPT5_Z1': 21, 'FrontierCheckVB5_2': 23, 'FrontierCheckPPT5_Y2': 25, 'FrontierCheckPPT5_Z2': 26, 'FrontierCheckVB5_3': 23, 'FrontierCheckPPT5_Y3': 30, 'FrontierCheckPPT5_Z3': 31, 'FrontierCheckVB5_4': 23, 'FrontierCheckPPT5_Y4': 30, 'FrontierCheckPPT5_Z4': 31, 'FrontierCheckVB5_5': 23, 'FrontierCheckPPT5_Y5': 30, 'FrontierCheckPPT5_Z5': 31, 'FrontierCheckFwd5_Code0': 13, 'FrontierCheckFwd5_R0': 15, 'FrontierCheckFwd5_S0': 15, 'FrontierCheckFwd5_Code1': 13, 'FrontierCheckFwd5_R1': 15, 'FrontierCheckFwd5_S1': 15, 'FrontierCheckFwd5_Code2': 13, 'FrontierCheckFwd5_R2': 15, 'FrontierCheckFwd5_S2': 15, 'FrontierCheckFwd5_Code3': 13, 'FrontierCheckFwd5_R3': 15, 'FrontierCheckFwd5_S3': 15, 'FrontierCheckFwd5_CodeOut': 10, 'FrontierCheckFwd5_OutR': 15, 'FrontierCheckFwd5_OutS': 15, 'FrontierCheckFwd5_Part0': 11, 'FrontierCheckFwd5_Part1': 11, 'FrontierCheckFwd5_Part2': 11, 'FrontierCheckFwd5_Part3': 11, 'FrontierCheckFwd5_Part4': 11, 'FrontierCheckFwd5_Part5': 11, 'FrontierFwd5CholPRData': 8, 'FrontierFwd5CholPR_S0': 7, 'FrontierFwd5CholPR_S1': 7, 'FrontierFwd5CholPR_S2': 7, 'FrontierFwd5CholPR_S3': 7, 'FrontierFwd5CholPR_S4': 7, 'FrontierFwd5CholPR_S5': 10, 'FrontierFwd5CholPSData': 8, 'FrontierFwd5CholPS_S0': 7, 'FrontierFwd5CholPS_S1': 7, 'FrontierFwd5CholPS_S2': 7, 'FrontierFwd5CholPS_S3': 7, 'FrontierFwd5CholPS_S4': 7, 'FrontierFwd5CholPS_S5': 10, 'FrontierFwd5CholQR1Data': 8, 'FrontierFwd5CholQR1_S0': 7, 'FrontierFwd5CholQR1_S1': 7, 'FrontierFwd5CholQR1_S2': 7, 'FrontierFwd5CholQR1_S3': 7, 'FrontierFwd5CholQR1_S4': 7, 'FrontierFwd5CholQR1_S5': 10, 'FrontierFwd5CholQS1Data': 8, 'FrontierFwd5CholQS1_S0': 7, 'FrontierFwd5CholQS1_S1': 7, 'FrontierFwd5CholQS1_S2': 7, 'FrontierFwd5CholQS1_S3': 7, 'FrontierFwd5CholQS1_S4': 7, 'FrontierFwd5CholQS1_S5': 10, 'FrontierPriceVM5_P0': 6, 'FrontierPriceVM5_P1': 6, 'FrontierPriceVM5_P2': 6, 'FrontierPriceVM5_P3': 6, 'FrontierPriceVM5_P4': 6, 'FrontierPriceVM5_D0': 6, 'FrontierPriceVM5_D1': 6, 'FrontierPriceVM5_D2': 6, 'FrontierCFast5_B0': 6, 'FrontierCFast5_B1': 6, 'FrontierCFast5_B2': 6, 'FrontierCFast5_B3': 6, 'FrontierCFast5_B4': 6, 'FrontierCFast5_B5': 6, 'FrontierCFast5_B6': 6, 'FrontierCFast5_B7': 6, 'FrontierCFast5_B8': 6}
DEFAULT_GIB = 2.5

spec = json.loads((ROOT / 'modules.json').read_text())
mods = {r['module']: r for r in spec['modules']}
deps = {m: [i for i in r['imports'] if i in mods] for m, r in mods.items()}
if ONLY is not None:
    if ONLY not in mods:
        sys.exit(f'unknown module {ONLY}')
    keep, stack = set(), [ONLY]
    while stack:
        m = stack.pop()
        if m not in keep:
            keep.add(m); stack.extend(deps[m])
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

base = [str(RUNTIME / 'compat')] + sorted(str(p) for p in (RUNTIME / 'deps').iterdir() if p.is_dir()) + [str(PREFIX / 'lib' / 'lean')]
LEAN_PATH = ':'.join([str(BUILD), str(RUNTIME / 'interface')] + base)
ENV = {**os.environ, 'LEAN_PATH': LEAN_PATH, 'PATH': f"{PREFIX / 'bin'}:{os.environ.get('PATH', '')}"}

def stamp():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')

def mem_avail_gib():
    return mem_field_gib('MemAvailable:')

def path_of(m, ext):
    return m.replace('.', '/') + ext

def prepare():
    """Place the verifier's ChallengeDeps root next to the compiled modules and compile CandidateSpec.lean."""
    (BUILD / 'ChallengeDeps').mkdir(parents=True, exist_ok=True); NOTES.mkdir(parents=True, exist_ok=True)
    root = next(p for p in sorted((RUNTIME / 'deps').iterdir()) if (p / 'ChallengeDeps.olean').is_file())
    shutil.copyfile(root / 'ChallengeDeps.olean', BUILD / 'ChallengeDeps.olean')
    out = BUILD / 'ChallengeDeps' / 'CandidateSpec.olean'
    if os.environ.get('RESUME_EXISTING') == '1' and out.is_file() and out.stat().st_size > 0:
        return
    with open(NOTES / 'CandidateSpec.txt', 'w') as note:
        rc = subprocess.call([str(LEAN), f'-j{min(16, CPU_COUNT)}', '-o', str(out), str(ROOT / 'CandidateSpec.lean')],
                             stdout=note, stderr=subprocess.STDOUT, cwd=str(ROOT), env=ENV)
    if rc != 0:
        sys.exit(f'CandidateSpec.lean did not compile (exit code {rc}); see {NOTES / "CandidateSpec.txt"}')

def audit():
    """Compile AxiomAudit.lean against the finished build and check the reported axioms."""
    out = subprocess.run([str(LEAN), f'-j{min(16, CPU_COUNT)}', str(ROOT / 'AxiomAudit.lean')], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, cwd=str(ROOT), env=ENV, text=True)
    (ROOT / 'axioms.txt').write_text(out.stdout)
    lines = [ln for ln in out.stdout.splitlines() if 'depends on axioms' in ln]
    good = out.returncode == 0 and len(lines) >= 3 and all(
        ln.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for ln in lines)
    print(out.stdout, end='')
    print('AXIOM AUDIT', 'PASSED' if good else 'FAILED', flush=True)
    return good

if not TIME.is_file() or not LEAN.is_file():
    sys.exit(f'required: GNU time at {TIME} and the Lean compiler at {LEAN}')
if AUDIT_ONLY:
    sys.exit(0 if audit() else 1)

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

if DRY:
    order, seen = [], set()
    def visit(m):
        if m in seen: return
        seen.add(m)
        for d in deps[m]: visit(d)
        order.append(m)
    for m in mods: visit(m)
    print('modules', len(mods), 'topological order ok; first', order[:3], 'last', order[-3:])
    print('LEAN_PATH', LEAN_PATH)
    sys.exit(0)

prepare()
if os.environ.get('RESUME_EXISTING') == '1':
    # Topological pass: mark a module 'ok' iff its .olean is present & non-empty and all deps are 'ok'
    progressed = True
    while progressed:
        progressed = False
        for m in mods:
            if state[m] == 'pending' and all(state[d] == 'ok' for d in deps[m]):
                op = BUILD / path_of(m, '.olean')
                if op.is_file() and op.stat().st_size > 0:
                    state[m] = 'ok'; done_count += 1; progressed = True
    if done_count:
        print(f'Resumed {done_count}/{len(mods)} pre-verified .oleans from cache', flush=True)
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
            state[m] = 'ok'; done_count += 1
        else:
            state[m] = 'failed'; failed += 1; skip_dependents(m)
            print(f'FAILED {m} exit code {rc}', flush=True)
    ready_list = sorted((x for x in mods if ready(x)), key=lambda x: (-desc_memo[x], -HEAVY.get(x, DEFAULT_GIB)))
    reserved = sum(g for (_, _, _, g, _) in running.values())
    wave = max(1, min(MAX_JOBS, len(running) + len(ready_list)))
    j_threads = max(2, min(32, CPU_COUNT // wave))
    for m in ready_list:
        if len(running) >= MAX_JOBS:
            break
        need = HEAVY.get(m, DEFAULT_GIB)
        if running and (mem_avail_gib() - need < MIN_FREE_GIB or reserved + need > RESERVE_CAP):
            continue
        out = BUILD / path_of(m, '.olean'); out.parent.mkdir(parents=True, exist_ok=True)
        if m.startswith(('FrontierFwd5Chol', 'FrontierPriceVM5_', 'FrontierCFast5_', 'FrontierPricePositivity5')):
            mj = 1
        elif m.startswith(('FrontierCheck', 'FrontierPriceLin', 'FrontierFwd5Lfwd')):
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
    if not running and not any(ready(m) for m in mods):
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
