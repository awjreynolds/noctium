"""Bind current live replay bundles to the reviewed portable build inputs."""
from replay_evidence import shared_graph

# esbuild 0.28.2 with the pinned source inputs and the installed archive layout.
# These pins are independent of the manifest written alongside the build outputs.
LIVE_GRAPH_OUTPUTS = {
    "web/TypedWitness.ScalarWitness.claim.js": "0d22b8ca9b5924d2fc1c118aff0e7edaf4f11fbb26c825516a21bd0421bc6940",
    "web/app.js": "3e19a5bb578d6eb2eeea61a16638c9b94dafb3278b4668dc5ad9aa79e1768f17",
    "web/chunk-42HSA45O.js": "322742cb9c7213a9d989abf93e23e2f37c4f29f7924c70b40d0e2f1654393584",
    "web/recover.js": "274d28c9b4f57230133475bdff90ef07edeb99256f5950f9d74e7965375c7649",
}
LIVE_GRAPH_SOURCES = {
    "application": "942347e8a564d36ab0962c32e80abc84692b59ba44f66e6b8384c3f64a8e85a2",
    "binding": "3cb85a333b7cf82d4fd27535d506b40fb52ef795772fcc2d9aa115983b57049d",
    "recovery": "302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd",
}
LIVE_GRAPH_SDK = {
    "typescript/dist/binding.js": "3bb5c24aa9f385b652dea9a3bf3f525243b6c704233721c8cc37beb2e65b726c",
    "typescript/dist/index.js": "c798b3b954984ad8ef297f0eda456b6bf1ee8827da8f0b612679452991dea90a",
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
