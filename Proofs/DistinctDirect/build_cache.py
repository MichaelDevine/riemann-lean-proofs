# Michael Devine | mike@circumjovial.com | https://circumjovial.com
# SPDX-License-Identifier: Apache-2.0
"""Content-checked inputs, staged Lean outputs, and atomic completion receipts."""
import fcntl
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
        return h.hexdigest()


def fingerprint(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def artifact(name):
    return Path(*name.split(".")).with_suffix(".olean")


def link_or_copy(source, target):
    """Install a fresh inode or link by rename. Never truncate an existing object."""
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as directory:
        stage = Path(directory) / "object"
        try:
            os.link(source, stage)
        except OSError:
            shutil.copyfile(source, stage)
        os.replace(stage, target)


def write_json(target, data):
    with tempfile.NamedTemporaryFile("w", dir=target.parent, delete=False) as out:
        json.dump(data, out, sort_keys=True, indent=1)
        out.write("\n")
    os.replace(out.name, target)


class BuildCache:
    def __init__(self, root, build, lean, search_paths):
        self.root, self.build = root, build
        self.manifest = json.loads((root / "simple-reuse.json").read_text())
        self.commit = subprocess.check_output([lean, "--githash"], text=True).strip()
        if self.commit != self.manifest["lean_commit"]:
            raise ValueError(f"Lean commit {self.commit} differs from {self.manifest['lean_commit']}")
        self.search_paths = list(map(Path, search_paths))
        self.donor = os.environ.get("SIMPLE_OLEANS")
        if self.donor:
            self.donor = Path(self.donor).resolve()
            if not self.donor.is_dir() or self.donor == build.resolve():
                raise ValueError("SIMPLE_OLEANS must name a separate extracted build directory")
        build.mkdir(parents=True, exist_ok=True)
        self.lock = (build / "driver.lock").open("a")
        try:
            fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise ValueError(f"Another build driver holds {self.lock.name}") from exc
        self.scratch = tempfile.TemporaryDirectory(prefix="active-", dir=build)
        self.view = Path(self.scratch.name)
        self.receipts = build / "receipts"
        self.receipts.mkdir(exist_ok=True)
        self.identity = {}
        self.simple = set()
        self.inputs = {}
        self.origin = {}
        self.external = {}
        challenge = self.external_object("ChallengeDeps")
        expected = self.manifest["challenge_olean_sha256"]
        if digest(challenge) != expected:
            raise ValueError(f"Unexpected ChallengeDeps.olean: {challenge}")
        self.external["ChallengeDeps"] = expected
        if self.donor and digest(self.donor / "ChallengeDeps.olean") != expected:
            raise ValueError("Incorrect ChallengeDeps.olean in SIMPLE_OLEANS")
        for target in (build, self.view):
            link_or_copy(challenge, target / "ChallengeDeps.olean")

    def external_object(self, module):
        rel = artifact(module)
        for directory in self.search_paths:
            if (directory / rel).is_file():
                return directory / rel
        raise ValueError(f"Missing verifier runtime module {module}")

    def external_sha(self, module):
        if module not in self.external:
            actual = digest(self.external_object(module))
            pins = self.manifest.get("runtime_oleans")
            if pins is not None and pins.get(module) != actual:
                raise ValueError(f"Unexpected verifier runtime object for {module}")
            self.external[module] = actual
        return self.external[module]

    def input_key(self, module, source_sha, imports, local):
        deps = {}
        for imp in imports:
            if imp in local or imp == "ChallengeDeps.CandidateSpec":
                deps[imp] = self.identity[imp]
            else:
                deps[imp] = self.external_sha(imp)
        self.inputs[module] = fingerprint([self.commit, self.external["ChallengeDeps"], source_sha, deps])

    def expected(self, module):
        if module == "ChallengeDeps.CandidateSpec":
            return {"source_sha256": self.manifest["candidate_source_sha256"],
                    "olean_sha256": self.manifest["candidate_olean_sha256"]}
        return self.manifest["modules"].get(module)

    def restore(self, module, source_sha, imports, local):
        """Restore if every dependency is live and this object's entire input identity agrees."""
        self.input_key(module, source_sha, imports, local)
        rel = artifact(module)
        target = self.build / rel
        receipt = self.receipts / (module + ".json")
        expected = self.expected(module)
        eligible = expected and expected["source_sha256"] == source_sha and all(
            dep in self.simple for dep in imports if dep in local or dep == "ChallengeDeps.CandidateSpec")
        prior = json.loads(receipt.read_text()) if receipt.is_file() else {}
        if target.is_file() and (eligible or prior.get("input") == self.inputs[module]):
            actual = digest(target)
            if eligible and actual == expected["olean_sha256"]:
                self.simple.add(module)
                self.register(module, actual, "simple-local")
                return True
            if prior.get("input") == self.inputs[module] and prior.get("object") == actual:
                self.register(module, actual, "local")
                return True
        if not (eligible and self.donor):
            return False
        src = self.donor / rel
        if not src.is_file():
            return False
        if digest(src) != expected["olean_sha256"]:
            raise ValueError(f"SHA-256 mismatch in the supplied simple cache for {module}")
        link_or_copy(src, target)
        self.simple.add(module)
        self.register(module, expected["olean_sha256"], "simple-donor")
        return True

    def register(self, module, sha, origin):
        link_or_copy(self.build / artifact(module), self.view / artifact(module))
        self.identity[module] = fingerprint([self.inputs[module], sha])
        self.origin[module] = origin

    def finish(self, module):
        """The compiler always writes to its new private view. Commit output before receipt."""
        obj = self.view / artifact(module)
        sha = digest(obj)
        link_or_copy(obj, self.build / artifact(module))
        write_json(self.receipts / (module + ".json"), {"input": self.inputs[module], "object": sha})
        self.identity[module] = fingerprint([self.inputs[module], sha])
        self.origin[module] = "compiled"
