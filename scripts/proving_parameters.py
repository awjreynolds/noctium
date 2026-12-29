import argparse
import hashlib
import os
from pathlib import Path
from urllib.request import urlopen

SOURCE = "https://srs.midnight.network"
SRS = {
    9: "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    10: "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
    11: "9901589d7956ff58be0d85569b2f455b77b58c3758026ffb5bbe4807000b96d1",
    12: "ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8",
    13: "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
    14: "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244",
    15: "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
    16: "09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6",
    17: "4a9ef6c7c0619aab74eede44b13e753e3ba54508a02dd3b7106a949aabb73b74",
}
SMALLEST = min(SRS)
DUST = {
    "dust/11/spend.bzkir": "450bb0cc949a3f992872ef4056533f5d33a9a3e1404eabe2aaf4f3183651b475",
    "dust/11/spend.prover": "f72bc408f850462f3dbdf83ad6c20c6bc227c30fd1a8fcdd3a7739b941e0a764",
    "dust/11/spend.verifier": "291c12d0f4bef7361a1b6d8516af2dc251819f31f469a4985d923d850fcbcb41",
}
ZSWAP = {
    "zswap/11/output.bzkir": "82d67ed5d3cb5d6438245a74a3421928831ea553ddecd308a7f36fb36ef3e033",
    "zswap/11/output.prover": "35cbb57d65b27b8995c48cd41b4a55e4396629867dc0053f5f576d9fa7a7a86e",
    "zswap/11/output.verifier": "da671824dd4bd8b4ae6495f6d6d8b62e64143f8f4500ddbc9406faa1f68a23d8",
    "zswap/11/sign.bzkir": "96e5b187b24604e3c504fc869f0f44df19cd28595f91a1a3df8431a944300861",
    "zswap/11/sign.prover": "358f454b7626e4561de817804a874d27feffa2e6bdb97a88aa9593b235f18c00",
    "zswap/11/sign.verifier": "1e1dd1bd91b0201661e7544794b4ee0a4535a371017f8f19d3f070431bf885d7",
    "zswap/11/spend.bzkir": "cd904c197c1fd931324345a8facfd9ddbd1c1895c94980ed3a0bf133ea6a3ad1",
    "zswap/11/spend.prover": "959548b90ad2002b24b7f0ebff241f4e30b610ae049fdbc03a2beba5a474c71e",
    "zswap/11/spend.verifier": "b2e25574aa0ccd553e0ec54d3b87de7595525ca1c7cb83fc35e154e60766d163",
}


def offline_environment():
    """Require an explicit parameter directory and disable fallback downloads."""
    directory = os.environ.get("MIDNIGHT_PP")
    if not directory or not Path(directory).is_dir():
        raise ValueError("set MIDNIGHT_PP to the verified proving parameter directory")
    return {**os.environ, "MIDNIGHT_PP": str(Path(directory).resolve()),
            "MIDNIGHT_PARAM_SOURCE": "file:///unavailable/"}


def key_degree(circuit_degree):
    return max(circuit_degree, SMALLEST)


def published_files():
    """Return the digest of every parameter file by its path in the folder."""
    return {f"bls_midnight_2p{k}": pin for k, pin in SRS.items()} | DUST | ZSWAP


def wrong_files(directory):
    return [name for name, pin in published_files().items()
            if not (directory / name).is_file()
            or hashlib.sha256((directory / name).read_bytes()).hexdigest() != pin]


def download(name):
    """Return one published file, or raise ValueError when its content is not the pinned one."""
    url = f"{SOURCE}/{name.replace('bls_midnight_', 'midnight-srs-')}"
    with urlopen(url, timeout=300) as response:
        content = response.read()
    if (digest := hashlib.sha256(content).hexdigest()) != published_files()[name]:
        raise ValueError(f"{url} does not have the pinned content: {digest}")
    return content


def fetch(directory, wrong):
    """Write the named files. A file changes only after its new content passed the check."""
    for name in wrong:
        target = directory / name
        content = download(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        partial = target.with_name(f"{target.name}.part")
        partial.write_bytes(content)
        partial.replace(target)


def main():
    parser = argparse.ArgumentParser(description="Check a folder of public proving parameters.")
    parser.add_argument("--fetch", action="store_true",
                        help="download each missing or changed file first")
    parser.add_argument("directory", type=Path)
    options = parser.parse_args()
    wrong = wrong_files(options.directory)
    if options.fetch:
        fetch(options.directory, wrong)
    elif wrong:
        raise SystemExit(f"missing or changed: {', '.join(wrong)}. "
                         f"Run python3 scripts/proving_parameters.py --fetch {options.directory}")


if __name__ == "__main__":
    main()
