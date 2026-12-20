"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "3f941ba630d6442a39755432def537ec22edf359a37d12c2bd2d1109cc1da7f7",
    "web/app.js": "a23360b610357d51453c3fc84c66ffe712ee19cf148610a256c2c45bfcbdaad0",
    "web/chunk-MGDUQFCZ.js": "ef15c883cb5b9e2fc7b1d6135d7a2dd0fd9de1c1a75d2c429e535edd969ddbe6",
    "web/chunk-Q67BHH4Y.js": "ba410122299c1c19fd07edf300e6d561fc45d47c5d836078b3eadedf27a55060",
    "web/recover.js": "161d2f1f5a7c9e3062259f29343918662b6954e0ea2154168dccbf95caf13853",
}
LIVE_GRAPH_SOURCES = {
    "application": "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "typescript/dist/transaction-host.d.ts": "e138e8409322b0b4bf09175a23f0ac9514b62946b12d6cbac8e0133e6d7f0e78",
    "typescript/dist/transaction-host.js": "b7bcd1098bb79207ffe45d13a658487d3c2f81b51ff23cce32d709bbad327e1a",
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
