import json

from development_chain import GENESIS, NODE_IMAGE, RELAY_IMAGE, SPEC_VERSION, TRANSACTION_VERSION
from proving_parameters import DUST, SOURCE, SRS

sizes = {"dust/11/spend.bzkir": 21358, "dust/11/spend.prover": 1149419, "dust/11/spend.verifier": 1356}
pins = {**DUST, **{f"bls_midnight_2p{k}": digest for k, digest in SRS.items()}}
sizes.update({f"bls_midnight_2p{k}": 192 * 2**k + 388 for k in SRS})
print(json.dumps({
    "node": NODE_IMAGE, "relay": RELAY_IMAGE,
    "policy": {"genesis": GENESIS, "specVersion": SPEC_VERSION, "transactionVersion": TRANSACTION_VERSION},
    "parameters": {name: {"size": sizes[name], "sha256": digest,
                          "url": SOURCE + "/" + name.replace("bls_midnight_", "midnight-srs-")}
                   for name, digest in pins.items()},
}))
