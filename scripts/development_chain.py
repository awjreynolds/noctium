import json
from pathlib import Path

RELEASES = Path(__file__).resolve().parents[1] / "midnight-releases.json"
GENESIS = "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf"
SPEC_VERSION = 3000000
TRANSACTION_VERSION = 4
RELAY_IMAGE = "node@sha256:e67514e5d0f6c46656005e1b693b2ec9d52e80b641307de684d4a015ba7a4eaf"


def published(release):
    [found] = [item for item in json.loads(RELEASES.read_bytes())["releases"]
               if item["name"] == release]
    return found


def published_image(release, repository):
    return f"{repository}@{published(release)['images'][repository]}"


NODE_IMAGE = published_image("node", "midnightntwrk/midnight-node")
RUNTIME = published("node")["developmentRuntime"]
INDEXER_IMAGE = published_image("indexer", "midnightntwrk/midnight-indexer")
