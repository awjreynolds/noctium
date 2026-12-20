"""Compare a measured named-result replay with its immutable predecessor."""
import hashlib
import json

BINDING = "node_modules/@noctium/sdk/dist/binding.js"
PREVIOUS = "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44"
CURRENT = "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0"
CONSTRUCTOR = "fc5254023c049c6965ca1beee7aece8f11d46b42a30694cfd82c7c030ada6ab3"


def client(previous):
    if previous.get(BINDING) != PREVIOUS:
        raise ValueError("unexpected predecessor SDK binding")
    return previous | {BINDING: CURRENT}


def read(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected regular readback file: {path}")
    with path.open("rb") as stream:
        data = stream.read(2**20 + 1)
    if len(data) > 2**20:
        raise ValueError(f"oversized evidence file {path}")
    return data


def digest(path):
    return hashlib.sha256(read(path)).hexdigest()


def expected(retained, pin):
    data = read(retained)
    if hashlib.sha256(data).hexdigest() != pin:
        raise ValueError("unexpected retained readback")
    report = json.loads(data)
    report["clientSha256"] = client(report["clientSha256"])
    if "constructorReadbackSha256" in report:
        if report["constructorReadbackSha256"] != CONSTRUCTOR:
            raise ValueError("unexpected constructor reference")
        constructor = expected(retained.with_name("sdk-constructor-readback.json"), CONSTRUCTOR)
        report["constructorReadbackSha256"] = hashlib.sha256(constructor).hexdigest()
    return (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()


def check(path, retained, pin):
    if read(path) != expected(retained, pin):
        raise ValueError(f"unexpected named SDK readback: {path}")
