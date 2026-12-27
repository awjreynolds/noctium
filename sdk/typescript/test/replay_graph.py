"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "c63099110f0e4f37d2332e614e78fe02f0b0db08542e72baeefda6a8da298eba",
    "web/app.js": "35c12335cf1f81e66879720c42bf24ecab5f88e52ef2fef3be5a90fccb3db2e2",
    "web/chunk-7LFVUU4M.js": "e73b2aaeddc3912f0964fb8adfc4de63f0f054c2095d56e5a2fbac4f5f40b517",
    "web/chunk-L7RLMDWD.js": "e5db04a756df090ff819174d7012efc0ce3b2f5896e9a265d4c923c04c76f4d2",
    "web/recover.js": "e3c305f5e3c4d8f2e3d1a925ba778755e350cb304d480e22cd009a435ec90baf",
}
LIVE_GRAPH_SOURCES = {
    "application": "5132b2210352bcaae1e782baf1c53b32707ac20c21ba4c91b54db90e5333ed0c",
    "binding": "a4bbfae7dae72daecabca08be77fd876e0d5ea79a9699256506961ea72c94750",
    "fixture": "eddf4bb863ee8affcc078647c76913449fe5165ff7adac730282dfa0ed373bc4",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "3c8117b5964e356275f03e3e345d8f4686e9600587e847eec2f43b2a05712c49",
    "typescript/dist/index.js": "b7b59511e070af7cdae152e277bad28447b100b94fc69b103e77486b822cd1ee",
    "typescript/dist/transaction-host.d.ts": "d1f8261d32533a99b1db2ed8df360b1b3c8e486839c0d260065671bf495f8830",
    "typescript/dist/transaction-host.js": "6d6fbb24df31d07fcdf5dc041ac56792a0c26ebe4d8f3d67d7ad7260aee40177",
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
