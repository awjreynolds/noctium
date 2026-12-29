# Temporary build tools

`experiments/` holds the frontend split tool. Run `python3 build/experiments/335/split.py` from the repository root to check the declaration table. Add `--write` to apply the split. Remove this page with the tool after integration.

After extracting the state reader, save the unsplit source with `cp Noctium/Frontend/Core.lean .lake/pre27.lean`. Each split checks four misplaced declaration prefixes and an unreachable part before writing files. After building the split compiler, run `python3 /Users/awjre/Work/nightlean/.lake/heavy.py python3 -B build/experiments/335/compare.py .lake/pre27.lean` to compare declaration hashes and registration order.
