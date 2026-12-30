# The website

`python3 -B scripts/build-site.py` writes the site to `build/noctium-site`. It needs Pandoc 3.9.0.2. It refuses links to missing files or headings of this repository, commands that no test lists, and pages whose saved digest differs. It does not open other websites or run the commands.

- `pages.json`: every page, its title and its source. Most pages come from [docs/guide](../docs/guide/README.md).
- `pages/`: the pages that exist only here.
- `home.html`, `layout.html`, `404.html`: the frame.
- `assets/`, `github.svg`: style, fonts and pictures.
- `FirstProof.lean`: the proof on the home page.
- `reviewed.json`: one digest for each reviewed page, together with its Markdown version. A digest cannot show that a person read the page. Change it only after you read the built page. When another branch changed the same pages, `python3 -B scripts/join-next.py` joins `next` and writes the digests again. It refuses a page that one side did not read, and a paragraph that both sides changed.
- `native-counts.json` records the reviewed counts of accepted, open and paused rows.
