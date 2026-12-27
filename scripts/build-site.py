import hashlib
import json
import re
import runpy
import subprocess
from html import escape, unescape
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
GUIDE = ROOT / "docs/guide"
OUTPUT = ROOT / "build/noctium-site"
TEST = runpy.run_path(str(ROOT / "tests/test_guide_examples.py"))
FENCE = TEST["FENCE"]
PAGES = json.loads((SITE / "pages.json").read_text())
SOURCE = "https://github.com/awjreynolds/noctium"
NOTICE = "There is no public download yet."
BANNED = re.compile(
    r"\b(secure|safe|audited|verified|bank[\s-]*grade|production[\s-]*ready|"
    r"end[\s-]*to[\s-]*end proof|parity|compatible with Compact|runs on Midnight)\b", re.I
)


def sources():
    pages = {}
    commands = {line for _, _, kind, body in TEST["blocks"]() if kind == "console"
                for line, _ in TEST["transcript"](body)}
    for name, kinds in TEST["TokenGuide"].pages.items():
        page = (GUIDE / f"{name}.md").read_text()
        fences = FENCE.findall(page)
        if [kind for kind, _ in fences] != kinds:
            raise ValueError(f"untested command or fence in {name}")
        for kind, body in fences:
            if kind in ("sh", "sh reject"):
                commands.update(body.splitlines())
        pages[name] = page
    local = pages["localnet"].split("To try another sequence,")[0]
    pages["localnet"] = re.sub(r"If one is missing, .*?retry\. ", "", local) + pages["localnet"].splitlines()[-1]
    diagnostics = (ROOT / "tests/guide-cases/diagnostics.md").read_text()
    pages["errors"] = "# Error messages\n\n" + pages["cheat-sheet"].split("\n\n")[-2]
    for match in list(FENCE.finditer(diagnostics))[:4]:
        pages["errors"] += "\n\n" + match[0]
    contract = next(FENCE.finditer(pages["first"]))[0]
    pages["index"] = f"""# Write Midnight smart contracts in Lean

Noctium is a Lean 4 compiler for Midnight smart contracts. Follow a 100-token faucet from its first ledger write to a rule against repeat claims. See how to publish a payout total while keeping the base and bonus as private inputs.

Local development only. The test node runs older rules. A local run does not establish support for an rc.2 network. Never use real funds.

{NOTICE} Read the [guide](first.md) or [browse the source]({SOURCE}).

## Spend from a reserve

{contract}

A claim of 7 leaves 93. So far, nobody receives the 7.

[Start with the first contract](first.md) to trace the ledger write, then [credit an account](state.md).
"""
    pages["status"] = "# Status and limits\n\n" + pages["README"].split("\n\n")[5]
    pages["status"] += "\n\n" + pages["localnet"].split("\n\n")[1].split(". ")[-1]
    pages["status"] += "\n\n" + pages["proof"].split("\n\n")[-2].split(". ")[-1]
    return pages, commands


def register():
    matrix = json.loads((ROOT / "docs/compatibility/compact-feature-matrix.json").read_text())
    profile = json.loads((ROOT / "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json").read_text())
    for key, field in (("ledger", "ledger"), ("zkir", "bundledZkir")):
        if profile[key] != matrix["baseline"][field] or profile[key] not in (GUIDE / "README.md").read_text():
            raise ValueError("target mismatch")
    rows = {row["id"]: row for row in matrix["features"]}
    if len(rows) != len(matrix["features"]):
        raise ValueError("duplicate capability")
    return rows


def claims(name, rows):
    ids = ["C-" + key for key in PAGES[name][1].split()]
    if not ids:
        raise ValueError(f"claim without row on {name}")
    for key in ids:
        if key not in rows:
            raise ValueError(f"claim without row on {name}: {key}")
        row = rows[key]
        if (row["noctiumStatus"] not in ("subset", "same-results") or not row["observedEvidence"]
                or row["compared"]["noctium"] not in ("source", "checker", "proof", "ledger")):
            raise ValueError(f"open row shown as working on {name}: {key}")
    return ids


def status_table(rows, selected):
    table = """<h2>Faucet features</h2>
<p>The register compares individual examples with Compact. A subset covers only some cases.
A matching result covers the examples compared. Neither establishes general equivalence or network support.</p>
<table><thead><tr><th>Feature</th><th>Comparison</th><th>Row</th></tr></thead><tbody>"""
    for key in sorted(selected):
        row = rows[key]
        label = {"subset": "Subset", "same-results": "Matching examples"}[row["noctiumStatus"]]
        table += f'<tr id="{key}"><td>{escape(row["surface"])}</td><td>{label}</td><td>{key}</td></tr>'
    table += "</tbody></table><h2>Features marked missing in the register</h2><ul>"
    for row in rows.values():
        if row["noctiumStatus"] == "missing":
            table += f'<li>{escape(row["surface"])} ({escape(row["id"])})</li>'
    return table + "</ul>"


def markdown(source):
    html = subprocess.run(["pandoc", "-f", "gfm-raw_html", "-t", "html5", "--wrap=none",
                           "--syntax-highlighting=none"], input=source, text=True,
                          capture_output=True, check=True).stdout
    return re.sub(r'href="([\w-]+)\.md(?=["#])', r'href="\1.html', html)


def layout(name, body, ids):
    nav = ""
    for key, (title, _) in PAGES.items():
        current = ' aria-current="page"' if name == key else ""
        nav += f'<a href="{key}.html"{current}>{escape(title)}</a>'
    links = " · ".join(f'<a href="status.html#{key}">{key}</a>' for key in ids)
    return f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(PAGES[name][0])} | Noctium</title><link rel="stylesheet" href="style.css">
<body><a class="skip" href="#main">Skip to content</a>
<header><div><a href="index.html">Noctium</a><span>Research preview · Local net only · No audit</span>
<a href="#guide">Guide</a></div></header>
<div class="layout"><nav id="guide" aria-label="Guide">{nav}</nav>
<main id="main" tabindex="-1">{body}<footer>Capability rows · {links}</footer></main></div></body></html>"""


def validate(files, commands):
    for name, html in files.items():
        visible = unescape(re.sub("<[^>]+>", "", html))
        if match := BANNED.search(visible):
            raise ValueError(f"banned wording on {name}: {match[0]}")
        if name in ("index.html", "README.html"):
            if NOTICE not in html.split("<code>", 1)[0]:
                raise ValueError(f"missing no-download notice before code on {name}")
        for href in re.findall('href="([^"]+)"', html):
            if name == "404.html" and href == "https://awjreynolds.github.io/noctium/":
                continue
            if href == SOURCE and name in ("index.html", "README.html"):
                continue
            if href.startswith("/"):
                raise ValueError(f"root-relative link on {name}: {href}")
            path, _, fragment = href.partition("#")
            target = files.get(path or name)
            if href != "style.css" and (target is None or fragment and f'id="{fragment}"' not in target):
                raise ValueError(f"dead link on {name}: {href}")
        for kind, code in re.findall(r'<pre class="([^"]+)"><code>(.*?)</code></pre>', html, re.S):
            if kind in ("sh", "sh reject"):
                for line in unescape(code).splitlines():
                    if line not in commands:
                        raise ValueError(f"untested command on {name}: {line}")
        for line in re.findall(r"<code>((?:noctium|docker|curl|git|npm|cargo) [^<\n]+)</code>", html):
            if unescape(line) not in commands:
                raise ValueError(f"untested command on {name}: {line}")


def render():
    if subprocess.check_output(["pandoc", "--version"], text=True).splitlines()[0] != "pandoc 3.9.0.2":
        raise ValueError("expected pandoc 3.9.0.2")
    pages, commands = sources()
    if pages.keys() != PAGES.keys():
        raise ValueError("claim without row or missing page")
    rows = register()
    claims_by_page = {name: claims(name, rows) for name in pages}
    selected = set().union(*claims_by_page.values())
    files = {}
    for name, page in pages.items():
        body = markdown(page)
        if name == "status":
            body += status_table(rows, selected)
        files[name + ".html"] = layout(name, body, claims_by_page[name])
    files["404.html"] = (SITE / "404.html").read_text()
    validate(files, commands)
    return files


def build():
    files = render()
    reviewed = json.loads((SITE / "reviewed.json").read_text())
    for name, html in files.items():
        shell = re.findall(r'<pre class="sh"><code>(.*?)</code></pre>', html, re.S)
        if shell and reviewed.get(name + ".sh") != fingerprint(json.dumps(shell)):
            raise ValueError(f"untested command change on {name}")
        if reviewed.get(name) != fingerprint(html):
            raise ValueError(f"claim without reviewed row on {name}")
    return {**files, "style.css": (SITE / "style.css").read_text()}


def fingerprint(html):
    return hashlib.sha256(html.encode()).hexdigest()


if __name__ == "__main__":
    files = build()
    OUTPUT.mkdir(parents=True, exist_ok=True)
    for filename, source in files.items():
        (OUTPUT / filename).write_text(source)
    print(f"PASS {len(files) - 1} pages, capability rows, commands, wording and links in {OUTPUT}")
