#!/usr/bin/env python3
# Michael Devine | mike@circumjovial.com | https://circumjovial.com
# SPDX-License-Identifier: Apache-2.0
"""Prepare an audited source tree for this proof without editing the published Lean files."""
import hashlib
import json
import shutil
import sys
from pathlib import Path

proof = Path(__file__).resolve().parent
owner = proof.parent / 'SimpleDirect'
target = Path(sys.argv[1]).resolve()
if target == proof or target == owner:
    raise SystemExit("Choose a separate replay directory.")
target.mkdir(parents=True, exist_ok=True)
sources = target / "src"
sources.mkdir(exist_ok=True)
modules = json.loads((proof / "modules.json").read_text())["modules"]
contact = b"-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com\n"
for entry in modules:
    name = entry["module"] + ".lean"
    original = proof / "src" / name
    if not original.is_file():
        original = owner / "src" / name
    data = original.read_bytes()
    expected = entry["sha256"]
    edited = hashlib.sha256(data).hexdigest() != expected
    if edited:
        data = data.removeprefix(contact)
        if hashlib.sha256(data).hexdigest() != expected:
            raise SystemExit(f"Source differs from the published module manifest: {name}")
    local = sources / name
    if local.exists():
        with local.open("rb") as existing:
            if hashlib.file_digest(existing, "sha256").hexdigest() != expected:
                raise SystemExit(f"Existing replay source differs: {local}")
    elif edited:
        local.write_bytes(data)
    else:
        shutil.copyfile(original, local)
for name in ("modules.json", "AxiomAudit.lean", "build_modules.py", "build_cache.py", "simple-reuse.json"):
    if (proof / name).is_file():
        shutil.copyfile(proof / name, target / name)
shutil.copyfile(owner / "CandidateSpec.lean", target / "CandidateSpec.lean")
print(f"Prepared {len(modules)} audited modules in {target}")
