"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "9419136bf13ac3d0522afe0f416dda7770b304b99d3b29ef0da5e7045f986c3e",
    "web/app.js": "519763c0ee4c5b4bf97121a323227712675b3b06766e6b9e727f4affad7f8291",
    "web/chunk-3ZVBBKJL.js": "2305bfaf569f79bb0d18da683d76d3c277989e21f61e59a5aa224be8ac42c030",
    "web/chunk-MTAG4R5A.js": "8a7ff73dae72aa509005a9136c1c9809d1ceb414b37872e089ccbf8ce6c9d7a0",
    "web/recover.js": "b49e42c7b5cebd3301954415dbbd40d4119cf35bef56943fc63c58366f7f1a62",
}
LIVE_GRAPH_SOURCES = {
    "application": "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "typescript/dist/transaction-host.d.ts": "4a96547358040785204f0d6ef7b843f624727a49d22a7b26cfe360f531daa61e",
    "typescript/dist/transaction-host.js": "5aa36337a7c36f08bf135d54e2c5b54ee68493866e46f8be185fa92608df3ded",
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
