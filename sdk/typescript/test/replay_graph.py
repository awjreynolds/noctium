"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "90d5b47fd35ce2584556ab8536ec650ae6b67014c86eabd894023b5c4fc2fec1",
    "web/app.js": "db8f12e0e3c76fe618e9db61cca24cdb4b49a27e4289c91879040be035437bbe",
    "web/chunk-53INFRKK.js": "01641a819bde3a3e8ba6c43aaa2676106fe36c5c7a09f9f501327f2630c11e21",
    "web/chunk-LGXAC72Q.js": "f6a0c88c3fa56376186b8509a2a212f7a35fe6d4ce556954157fc423a3c9e7bb",
    "web/recover.js": "1a6abbfda434919c3c13daca4a8904fd23b443225846a094c5aef21f22af1562",
}
LIVE_GRAPH_SOURCES = {
    "application": "5132b2210352bcaae1e782baf1c53b32707ac20c21ba4c91b54db90e5333ed0c",
    "binding": "a4bbfae7dae72daecabca08be77fd876e0d5ea79a9699256506961ea72c94750",
    "fixture": "8f00cf00010b93aa1e78515925aa4cc97e8ff823350b9236f2726017a5a12867",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "4820a2ac3d6c07981fc7d1e5d2e3f9db411d7204e5894b1862b1d58f5bb688cc",
    "typescript/dist/index.js": "0d9a93b67ed8037988ae1c320c23a9a028ccb1bb4db83ee73c11c478512bde09",
    "typescript/dist/transaction-host.d.ts": "d1f8261d32533a99b1db2ed8df360b1b3c8e486839c0d260065671bf495f8830",
    "typescript/dist/transaction-host.js": "99f9e5fa8b1af0d510d413022c0bce258091db3833076acdf4b54b5c66955ba4",
}


def verify_live_graph(build):
    outputs = {name: digest for name, digest in build.items() if name.startswith("web/")}
    installed = build.get("installedFiles")
    def require(condition, reason):
        if not condition:
            raise ValueError(f"unexpected live SDK application graph: {reason}")

    require(outputs.keys() == LIVE_GRAPH_OUTPUTS.keys(), "output names")
    for name, pin in LIVE_GRAPH_OUTPUTS.items():
        require(outputs[name] == pin, name)
    for name, pin in LIVE_GRAPH_SOURCES.items():
        require(build.get(name) == pin, name)
    require(isinstance(installed, dict), "installed files")
    for name, pin in LIVE_GRAPH_SDK.items():
        require(installed.get(name) == pin, name)


def checked_live_graph(work, build):
    graph = shared_graph(work)
    verify_live_graph(build | graph)
    return graph
