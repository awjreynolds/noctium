# Historical composition artifact rebuild

This check rebuilt the plan and ZKIR artifacts used by the two recorded native
composition transactions. It did not generate verifier keys or proofs, and it
did not contact a node or deploy a contract.

## Inputs and source caveat

The 30432 receipt names compiler commit
`64dea51821051b7f64273eb698173c7ae6602a7a`, tree
`5ef7c4633115bd0d7e236fe5c13a211d5ad5eb79`. The 30556 receipt names compiler
commit `71b87c4b9dd1179acc115978d19b1600130184ec`, tree
`93a131a14dd53a94d94037b14d93ead2e03f9d97`.

Both were extracted with `git archive` into separate scratch trees. Each tree
started with no `.lake` cache. Builds ran with `LEAN_PATH`, `LEAN_SRC_PATH` and
`LAKE_PATH` unset. Both target profile files had SHA-256
`02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093`.

The 64dea518 archive does not contain `tests/IndependentComposition.lean`.
For the 30432 rebuild, I copied this file from commit 71b87c4 into the clean
archive. Its SHA-256 is
`e1b8a43ac92d0e869a26f5836a350a7440b7ff6c31672b37453d27df87025d35`, matching
the source hash recorded in both receipts. The 30432 result therefore qualifies
the exact compiler commit with the receipt-pinned source bytes, not an
unmodified 64dea518 tree.

## Rebuild command

From the repository root, set the tree variables to empty directories and the
result variables to new output paths, then run:

```sh
mkdir -p "$TREE_30432" "$TREE_30556"
git archive 64dea51821051b7f64273eb698173c7ae6602a7a | tar -x -C "$TREE_30432"
git archive 71b87c4b9dd1179acc115978d19b1600130184ec | tar -x -C "$TREE_30556"
git show 71b87c4b9dd1179acc115978d19b1600130184ec:tests/IndependentComposition.lean \
  > "$TREE_30432/tests/IndependentComposition.lean"

(cd "$TREE_30432" && env -u LEAN_PATH -u LEAN_SRC_PATH -u LAKE_PATH \
  lake exe noctium compile tests/IndependentComposition.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$RESULT_30432")
(cd "$TREE_30556" && env -u LEAN_PATH -u LEAN_SRC_PATH -u LAKE_PATH \
  lake exe noctium compile tests/IndependentComposition.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --output "$RESULT_30556")
```

Run the compile commands from their matching extracted trees. Keep each result
path fresh and outside its source archive.

The 30432 and 30556 runs each reported zero circuit relations and two native
entrypoint relations. Their `noctium.json` files set `deployable` to false,
mark both native relations unqualified, and list four artifacts with role
`ledger`. The metadata maps each Impact plan to its named ZKIR relation.

## Exact artifact hashes

The historical caller and callee receipts from this rebuild are not retained.
The current `independent-composition-receipt.json` records a Ledger 10 run at
heights 353–363 and names neither compiler commit from this rebuild, so it does
not establish those historical hashes or directory identity.

The historical run description says its JSON checks reused `strict_json_bytes`
from `scripts/proofs/check-private-claim-lowering.py` and checked the profile,
artifact metadata, four receipt-pinned hashes, both relation version headers,
and each plan-to-relation filename mapping. The old receipts are absent, so the
four historical hash comparisons cannot be checked from the current tree.

## Negative controls

I changed `increment count by 1` to `increment count by 2` in a temporary copy
of the 30556 source. The caller plan and relation kept their expected hashes.
The callee plan and relation changed after the source edit. The source was
restored after the build.

I also appended one newline byte to a copy of the caller relation. Strict JSON
parsing still succeeded, but its digest no longer matched the receipt pin. This
confirms the byte check rejects a semantically harmless file change.

At the time of this rebuild, a selection script accepted the pinned output
directory. It rejected a wrong caller pair, crossed caller/callee relations and
an output copy without the callee relation. The script was removed later because
no job ran it. Commit 3a3d513a still holds it as
`scripts/proofs/check-historical-composition-selection.py`. The two receipts are
dated records, and no current check repeats this selection.
