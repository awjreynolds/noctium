"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "d98194ea631b616484c8db9238fe8eeebd8deac2e507ce9e5eccd0920017a38b",
    "web/app.js": "f98a1551e568ab073d8eef54c02200d26d1f2d2f5c54adabb4ac560213a8e2bb",
    "web/chunk-LUQEOPQ2.js": "cc2ed7f994aad03cd1081dc0e3eec15881dae2c98ae4cb15b0b6ffc22a230d7d",
    "web/chunk-VBFEMWKP.js": "2df050adfc9de23fa21ad5baeb1cdfe1a961c0b36e2a4f1987eebcf9b4d48080",
    "web/recover.js": "7c28d87234a698106ec861c7d9bba6504b21ab4b0111f9189a50015c4b21aa00",
}
LIVE_GRAPH_SOURCES = {
    "application": "05952378856a04eb32c235a68b7c3479287bc3cf2bb1a0bf62f8a010d375f979",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "typescript/dist/transaction-host.d.ts": "b7c9f6272bde4231f554beb929d7d8d901d5a1b9484ed7a47c63a9f0f18af7fb",
    "typescript/dist/transaction-host.js": "46aae689d6c80216fe7041eb1f78992a133912763217bb8fcce084632dd0a59d",
}


def verify_live_graph(build):
    outputs = {name: digest for name, digest in build.items() if name.startswith("web/")}
    installed = build.get("installedFiles")
    if (outputs != LIVE_GRAPH_OUTPUTS
            or any(build.get(name) != pin for name, pin in LIVE_GRAPH_SOURCES.items())
            or not isinstance(installed, dict)
            or any(installed.get(name) != pin for name, pin in LIVE_GRAPH_SDK.items())):
        raise ValueError("unexpected live SDK application graph")


def checked_live_graph(work, build):
    graph = shared_graph(work)
    verify_live_graph(build | graph)
    return graph
