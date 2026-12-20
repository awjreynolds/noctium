"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "3f941ba630d6442a39755432def537ec22edf359a37d12c2bd2d1109cc1da7f7",
    "web/app.js": "836a7174dfe43014bcbdd308d55b0e0c5bf3ff035cb4fa1dcc79c78ad5bc695e",
    "web/chunk-CKYIU37L.js": "8728b3f76dad54d87fbe4fc17b3ecfc8985bf6735ba2f39f1e3e254999f2ed18",
    "web/chunk-Q67BHH4Y.js": "ba410122299c1c19fd07edf300e6d561fc45d47c5d836078b3eadedf27a55060",
    "web/recover.js": "d5bacebff10ad776750d3ffe85739fba430b153630fc9d669a403365465240aa",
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
    "typescript/dist/transaction-host.js": "5a5bce26580520b8b7b56dacbb4aeb2afba100f4b6eff935622f6a337122ddfd",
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
