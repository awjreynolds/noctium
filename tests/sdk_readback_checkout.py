"""Build a small Git checkout with six current SDK readback records for the tests."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[1]
NAMED = runpy.run_path(str(ROOT / "scripts/proofs/sdk_named_readback.py"))
COUNTS = {"sdk-constructor-readback.json": 65536, "sdk-inspect-readback.json": 65536,
          "sdk-scalar-readback.json": 65536, "sdk-caller-readback.json": 131072,
          "sdk-pair-witness-readback.json": 131072, "sdk-pair-arguments-readback.json": 131072}
INSPECT = NAMED["INSPECT"]
MANIFEST = "build/noctium.json"


def git(root, *arguments):
    return subprocess.run(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.invalid",
         "-c", "commit.gpgsign=false", *arguments],
        cwd=root, check=True, capture_output=True, text=True).stdout.strip()


class Checkout:
    """Hold current records under docs/development and a new set under build/readbacks."""

    def __init__(self, root):
        self.root = root.resolve()
        self.new = self.root / "build/readbacks"
        self.current = self.root / "docs/development"
        self.digests = {}
        git(self.root, "init", "-q")
        for name in ("Noctium/Compiler.lean", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean",
                     "lake-manifest.json", "lean-toolchain", "runtime/source.rs"):
            self.write(name, name.encode())
        self.write(".gitignore", b"build/\n")
        target = (ROOT / NAMED["TARGET"]).read_bytes()
        self.write(NAMED["TARGET"], target)
        self.write(MANIFEST, json.dumps({"targetProfile": json.loads(target)}).encode())
        self.commit("sources")
        self.run()
        self.renew()
        self.commit("records")
        self.run()

    def specs(self):
        return [{"RUNTIME": f"docs/development/{name}", "COUNT": count,
                 "READBACK": self.digests[name]} for name, count in COUNTS.items()]

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)

    def commit(self, message):
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "--allow-empty", "-m", message)

    def body(self, name):
        """Give the values that every run of the unchanged circuit measures."""
        body = {"operation": name.removesuffix("-readback.json"), "count": COUNTS[name],
                "releaseCredit": False, "clientSha256": NAMED["CLIENT"],
                "resultsSha256": hashlib.sha256(name.encode()).hexdigest()}
        if name == INSPECT:
            body["constructorReadbackSha256"] = NAMED["digest"](self.new / NAMED["CONSTRUCTOR"])
        return body

    def run(self):
        """Write a new set the way the native checks do."""
        for path in self.new.glob("*"):
            path.unlink()
        for name in COUNTS:
            NAMED["record"](self.new / name, self.root / MANIFEST, self.root, self.body(name))

    def renew(self):
        """Make the new set the current one."""
        for name in COUNTS:
            content = (self.new / name).read_bytes()
            self.write(f"docs/development/{name}", content)
            self.digests[name] = hashlib.sha256(content).hexdigest()

    def change(self, path, **fields):
        """Change fields of one record and keep its form."""
        path.write_bytes(NAMED["render"](json.loads(path.read_bytes()) | fields))
        if path.parent == self.current:
            self.digests[path.name] = NAMED["digest"](path)

    def drop(self, path, *keys):
        """Take fields out of one record and keep its form."""
        report = json.loads(path.read_bytes())
        for key in keys:
            del report[key]
        path.write_bytes(NAMED["render"](report))
        self.change(path)

    def make_old(self, path):
        """Give one record the format of 20 December, without commit, compiler and target."""
        self.drop(path, *NAMED["IDENTITY"])
        self.change(path, schemaVersion=1)
