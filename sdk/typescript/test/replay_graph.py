"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "d98194ea631b616484c8db9238fe8eeebd8deac2e507ce9e5eccd0920017a38b",
    "web/app.js": "3acf330fb790f07ef45d9c1efb22902010a5e539c564197e45adf06e917d5903",
    "web/chunk-LUQEOPQ2.js": "cc2ed7f994aad03cd1081dc0e3eec15881dae2c98ae4cb15b0b6ffc22a230d7d",
    "web/chunk-YHT4LTMK.js": "61a053900400571a239230ee72f8684ebc1579963537ae55674be429a7290c68",
    "web/recover.js": "d59d395993dc4ce31bb925ef85a7ebe79b5638c40c8980c1dc93a10ee9f1dafb",
}
LIVE_GRAPH_SOURCES = {
    "application": "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
    "typescript/dist/transaction-host.d.ts": "eb23f2704083147dc41611d1aa45e6543b3b285cc83d201d0799b2131570fe97",
    "typescript/dist/transaction-host.js": "a9385650d77053b441e17a3c190dc2885d15672c2026f77562e2951dd93dbfc2",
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
