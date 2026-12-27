"""Match applied calls to unique bundle labels in a live receipt."""


def applied_labels(entries, transactions):
    labels = {}
    for label, entry in entries.items():
        labels.setdefault(entry.rsplit(".", 1)[-1], []).append(label)
    return {labels[name][0] for step in transactions
            if step.get("outcome") == "TxApplied" and step.get("event") == "ContractCall"
            for name in step.get("entryPoints", []) if len(labels.get(name, [])) == 1}
