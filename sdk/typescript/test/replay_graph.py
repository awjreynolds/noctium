"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "81a77d43dbbf8445079a64cd7b2c08507165290c0c72f4a748f5dc63d059a371",
    "web/app.js": "eaa9dd6f45b2e28c784ef715c9a63d1ed4a46eb8c99873ab48133ccb6b976f0b",
    "web/chunk-CKGWGART.js": "ecab82fbc98173a8ba54106ba34e31617db53ff1cd7b1c9166606fb036ed225b",
    "web/chunk-OMBV6YCZ.js": "f7694f8305e49ef4350e9b0baeb2e2222d92b95c1317437ae53eafc0e7ce10ac",
    "web/recover.js": "8beb74982270c039705de744be073320f731af0d06011a3b00e064b26c8c0ba9",
}
LIVE_GRAPH_SOURCES = {
    "application": "5132b2210352bcaae1e782baf1c53b32707ac20c21ba4c91b54db90e5333ed0c",
    "binding": "a4bbfae7dae72daecabca08be77fd876e0d5ea79a9699256506961ea72c94750",
    "fixture": "eddf4bb863ee8affcc078647c76913449fe5165ff7adac730282dfa0ed373bc4",
    "recovery": "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "0c8b8b81fc4fe24bd113c88f21e63e36355a76cf52973e1bf30749e5560e2f47",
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
