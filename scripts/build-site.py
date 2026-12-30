import hashlib
import json
import posixpath
import re
import runpy
import shutil
import subprocess
import sys
from functools import cache
from html import escape, unescape
from pathlib import Path
from string import Template

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
GUIDE = ROOT / "docs/guide"
PICTURES = (ROOT / "docs/assets/compiler.svg",)
OUTPUT = ROOT / "build/noctium-site"
TEST = runpy.run_path(str(ROOT / "tests/test_guide_examples.py"))
FENCE = TEST["FENCE"]
PAGES = json.loads((SITE / "pages.json").read_text())
BASE = "https://awjreynolds.github.io/noctium/"
SOURCE = "https://github.com/awjreynolds/noctium"
NAV = {"start": "Docs", "how-it-works": "How it works", "examples": "Examples", "guarantees": "Guarantees", "roadmap": "Roadmap"}
STATUS = "Research preview · Local net only · No audit"
NOTICE = "No release has been published"
OLD_PAGES = ("start", "language", "examples", "proof", "guarantees", "roadmap", "audit", "clients",
             "compact", "agents")
OLD_FILES = ("index.html", "llms.txt", "LICENSE.txt", "FirstProof.lean", "assets/main.css",
             "assets/site.js", "assets/mark.svg")
HOME_FILES = ("index.html", "assets/main.css", "assets/site.js", "assets/mark.svg", "assets/glass-n.jpg",
              "assets/inter-latin-wght-normal.woff2", "assets/instrument-serif-latin-400-italic.woff2")
HOME_LIMIT = 230_000
PAGE_LIMIT = 60_000
CONTROLS = ('id="search"', 'id="slider"', 'id="empty"', 'class="tabs"')
BANNED = re.compile(
    r"\b(secure|safe|audited|verified|bank[\s-]*grade|production[\s-]*ready|"
    r"end[\s-]*to[\s-]*end proof|parity|compatible with Compact|runs on Midnight)\b", re.I
)
STALE = re.compile(r"Ledger 9|ZKIR 3\b|\b3\.2\.[01]\b|\b0\.3[67]\.\d|Big Bang|December|\b[0-9a-f]{40}\b")
PAUSED = re.compile(r"\b(?:Swift|Kotlin|Android)\b|\bC\+\+|C/C\+\+")
AUDITOR = re.compile(r"\b(?:Noctium|we) (?:\w+ )?(?:audits?|certif(?:y|ies)|approves?)\b", re.I)
REMOTE = re.compile(r"https?:|//|@import|fetch\(|XMLHttpRequest|sendBeacon|WebSocket|EventSource|"
                    r"import\(|localStorage|sessionStorage|indexedDB|\.cookie")
SCRIPT = re.compile(r'<script defer src="(?:\.\./|\./)assets/site\.js\?v=\w+"></script>')
TOKENS = re.compile(
    r'(&quot;.*?&quot;|\b(?:import|open|scoped|noctium_circuit|noctium_contract|where|public|private|let|'
    r"assert|output|end|theorem|by|omega|cell|map|constructor|initialize|entry|uses|read|write|insert|"
    r"member|as|when|sealed|def|do|apply|intro|exact|payout_rule|unless|throw)\b|"
    r"\b(?:UIntRange|UInt|Nat|Bool|Bytes32|Native|Noctium|Frontend|Std)\b|\b\d+\b|"
    r"\b(?:add|sub|eq|disclose|missing|call|refuse)\b)"
)


def drawing(path, size=18):
    return (f'<svg width="{size}" height="{size}" viewBox="0 0 24 24" aria-hidden="true" fill="none" '
            'stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round">'
            f'<path d="{path}"/></svg>')


ICONS = {
    "arrow": drawing("M4 12h16m-7-7 7 7-7 7"),
    "external": drawing("M6 18 18 6M6 6h12v12", 15),
    "code": drawing("m8 6-6 6 6 6m8-12 6 6-6 6m-2-15-4 18"),
    "glass": drawing("M20 20l-4.5-4.5 M17 10a7 7 0 1 1-14 0 7 7 0 1 1 14 0"),
    "github": (SITE / "github.svg").read_text().strip(),
}


def highlight(match):
    word = match[0]
    if word.isdigit():
        kind = "num"
    elif word[0].isupper():
        kind = "type"
    elif word in ("add", "sub", "eq", "disclose", "missing", "call", "refuse"):
        kind = "fn"
    else:
        kind = "text" if word.startswith("&quot;") else "kw"
    return f'<span class="{kind}">{word}</span>'


def lean(source):
    return '<pre class="lean"><code>' + TOKENS.sub(highlight, escape(source.strip())) + "</code></pre>"


def home(counts):
    circuit = (ROOT / "examples/BoundedScalars.lean").read_text().split("noctium_contract")[0]
    return Template((SITE / "home.html").read_text()).substitute(
        ICONS, accepted=counts["accepted"],
        qualification="." if counts["accepted"] else (
            ", because none has accepted evidence for the current code and Midnight versions. "
            "This counts evidence, not failed tests."),
        source=SOURCE, circuit=lean(circuit), lemma=lean((SITE / "FirstProof.lean").read_text()))


def guide():
    pages = {}
    commands = {line for _, _, kind, body in TEST["blocks"]() if kind == "console"
                for line, _ in TEST["transcript"](body)}
    commands.update(TEST["PARAMETER_COMMANDS"])
    for name, kinds in TEST["TokenGuide"].pages.items():
        page = (GUIDE / f"{name}.md").read_text()
        fences = FENCE.findall(page)
        if [kind for kind, _ in fences] != kinds:
            raise ValueError(f"untested command or fence in {name}")
        for kind, body in fences:
            if kind in ("sh", "sh reject"):
                commands.update(body.splitlines())
        pages[f"docs/guide/{name}.md"] = page
    local = pages["docs/guide/localnet.md"]
    tested = re.sub(r"If one is missing, .*?retry\. ", "", local.split("To try another sequence,")[0])
    pages["docs/guide/localnet.md"] = tested + local.splitlines()[-1]
    return pages, commands


def sources(counts=None):
    documents, commands = guide()
    diagnostics = (ROOT / "tests/guide-cases/diagnostics.md").read_text()
    pages = {}
    for name, (_, _, path, _) in PAGES.items():
        pages[name] = documents.pop(path, None) or (ROOT / path).read_text()
    pages["errors"] += "\n" + "\n\n".join(m[0] for m in list(FENCE.finditer(diagnostics))[:4])
    workflow = (ROOT / ".github/workflows/ci.yml").read_text()
    commands.update(line for kind, body in FENCE.findall(pages["how-it-works"]) if kind == "sh"
                    for line in body.splitlines() if f"run: {line}\n" in workflow)
    if documents:
        raise ValueError(f"guide page without a site page: {', '.join(documents)}")
    if counts is None:
        counts = native_counts()
    pages["index"] = home(counts)
    pages["guarantees"] = Template(pages["guarantees"]).substitute(
        counts, qualification="" if counts["accepted"] else (
            "This does not mean that nothing works. It means that no row has accepted evidence for the "
            "current code and Midnight versions. It is not a count of failed tests."))
    return pages, commands


def qualified_counts(rows, reviewed, waiting):
    statuses = [row["status"] for row in rows]
    if (len(rows) != 220 or len({row["id"] for row in rows}) != 220 or statuses.count("paused") != 1
            or set(statuses) - {"accepted", "needs evidence", "needs implementation", "blocked", "paused"}):
        raise ValueError("review native evidence counts on home and guarantees")
    if "accepted" in statuses:
        PENDING["require_current"](waiting, ["docs/compatibility/native-220.json"], "native register")
    PENDING["check_credit"](reviewed, waiting, rows, [])
    return {"accepted": statuses.count("accepted"), "open": len(rows) - statuses.count("accepted") - 1, "paused": 1}


sys.path.insert(0, str(ROOT / "scripts"))
PENDING = runpy.run_path(str(ROOT / "scripts/pending_evidence.py"))


def native_counts():
    doc = PENDING["read"](ROOT / PENDING["LIST"])
    native = PENDING["read"](ROOT / "docs/compatibility/native-220.json")
    waiting = PENDING["uncertain"](doc["reviewed"], PENDING["records"](ROOT)[1], PENDING["pending"](doc["pending"]))
    return qualified_counts(native["rows"], doc["reviewed"], waiting)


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
    ids = ["C-" + key for key in PAGES[name][3].split()]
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
    table = """<h2 id="status-by-feature">Status by feature</h2>
<p>These historical comparisons with Compact cover individual examples. They do not count as current native evidence. A subset covers only some cases.
A matching result covers the examples compared. Neither establishes general equivalence or network support.</p>
<table><thead><tr><th>Feature</th><th>Comparison</th><th>Row</th></tr></thead><tbody>"""
    for key in sorted(selected):
        row = rows[key]
        label = {"subset": "Subset", "same-results": "Matching examples"}[row["noctiumStatus"]]
        table += f'<tr id="{key}"><td>{escape(row["surface"])}</td><td>{label}</td><td>{key}</td></tr>'
    table += "</tbody></table>"
    for status, title in (("missing", "Features marked missing"), ("paused", "Features marked paused")):
        table += f"<h3>{title}</h3><ul>"
        for row in rows.values():
            if row["noctiumStatus"] == status:
                table += f'<li>{escape(row["surface"])} ({escape(row["id"])})</li>'
        table += "</ul>"
    return table


def headings(path):
    titles = re.findall(r"^#+ (.+)$", path.read_text(), re.M)
    return {re.sub(r"[^\w\- ]", "", title.lower()).replace(" ", "-") for title in titles}


def relink(page, name):
    here = (ROOT / PAGES[name][2]).parent
    slugs = {(ROOT / path).resolve(): slug for slug, (_, _, path, _) in PAGES.items() if path}

    def target(match):
        href = match[1]
        if href.startswith(("https://", "/", "#")):
            return match[0]
        path, mark, fragment = href.partition("#")
        found = (here / path).resolve()
        if found in PICTURES:
            return f"](../assets/{found.name})"
        if found in slugs:
            return f"](../{slugs[found]}/{mark}{fragment})"
        if not found.exists():
            raise ValueError(f"dead link on {name}: {href}")
        kind = "tree" if found.is_dir() else "blob"
        return f"]({SOURCE}/{kind}/main/{found.relative_to(ROOT)}{mark}{fragment})"

    return re.sub(r"\]\(([^)\s]+)\)", target, page)


@cache
def markdown(source):
    html = subprocess.run(["pandoc", "-f", "gfm-raw_html", "-t", "html5", "--wrap=none",
                           "--syntax-highlighting=none"], input=source, text=True,
                          capture_output=True, check=True).stdout
    html = re.sub(r'(<pre class="lean[^"]*"><code>)(.*?)(</code></pre>)',
                  lambda m: m[1] + TOKENS.sub(highlight, m[2]) + m[3], html, flags=re.S)
    return re.sub(r'<p><a href="([^"]+)">(Next, [^<]+)</a></p>\s*$',
                  rf'<a class="next" href="\1">\2 {ICONS["arrow"]}</a>', html)


def article(name, body):
    side, section = "", ""
    for key, (title, group, _, _) in PAGES.items():
        if key == "index":
            continue
        if group != section:
            section = group
            side += f"<strong>{group}</strong>"
        current = ' aria-current="page"' if key == name else ""
        side += f'<a href="../{key}/"{current}>{escape(title)}</a>'
    return f"""<div class="wrap docs"><aside aria-label="Guides">{side}</aside><article>
<details><summary>All guides</summary>{side}</details>
<div class="meta"><span>{PAGES[name][1]}</span><a href="index.md.txt">Markdown {ICONS["external"]}</a></div>
<p class="pill"><i></i> {STATUS}</p>
{body}</article></div>"""


def layout(name, body, ids, versions):
    root = "./" if name == "index" else "../"
    title = "Noctium · Prove rules about your contracts" if name == "index" else f"{PAGES[name][0]} · Noctium"
    first = re.sub("<[^>]+>", "", re.search(r"<p>(.*?)</p>", body, re.S)[1])
    description = re.match(r".{0,200}[.?!:](?=\s|$)|.{0,200}", unescape(first), re.S)[0]
    nav = "".join(f'<a href="{root}{key}/"{" class=\"on\"" if key == name else ""}>{label}</a>'
                  for key, label in NAV.items())
    results = "".join(f'<a href="{root}{key}/" data-page="{key}">{escape(label)}<small>{group}</small></a>'
                      for key, (label, group, _, _) in PAGES.items() if key != "index")
    rows = " · ".join(f'<a href="{root}guarantees/#{key}">{key}</a>' for key in ids)
    rows = "" if name == "index" else f'<p class="rows">Capability rows · {rows}</p>'
    return Template((SITE / "layout.html").read_text()).substitute(
        ICONS, **versions, root=root, title=escape(title), description=escape(description), nav=nav,
        results=results, rows=rows, source=SOURCE, body=body if name == "index" else article(name, body))


def check_wording(name, html, counts=None):
    visible = unescape(re.sub("<[^>]+>", "", html))
    if name in ("index.html", "guarantees/index.html"):
        count = (native_counts() if counts is None else counts)["accepted"]
        phrase = ("count today." if count else "count today,") if name == "index.html" else "rows count today."
        visible = visible.replace(f"{count} of 220 {phrase}", "", 1)
    if re.search(r"\b177\b", visible):
        raise ValueError(f"stale evidence count on {name}")
    if match := BANNED.search(visible):
        raise ValueError(f"banned wording on {name}: {match[0]}")
    if match := STALE.search(html):
        raise ValueError(f"outdated version or pin on {name}: {match[0]}")
    if match := AUDITOR.search(visible):
        raise ValueError(f"audit claim on {name}: {match[0]}")
    active = re.sub(r"<(tr|p|li)\b.*?</\1>", lambda m: "" if "paused" in m[0].lower() else m[0], html,
                    flags=re.S)
    if match := PAUSED.search(active):
        raise ValueError(f"paused host shown as active on {name}: {match[0]}")
    if name in ("index.html", "start/index.html") and NOTICE not in html.split("<code>", 1)[0]:
        raise ValueError(f"missing no-release notice before code on {name}")


def check_source_link(name, href):
    match = re.fullmatch(re.escape(SOURCE) + r"/(?:blob|tree)/main/([^#]+)(?:#(.+))?", href)
    if not match or not (ROOT / match[1]).exists():
        raise ValueError(f"dead source link on {name}: {href}")
    if match[2] and match[2] not in headings(ROOT / match[1]):
        raise ValueError(f"dead source link on {name}: {href}")


def check_links(name, html, files):
    for href in re.findall(r'(?:href|src|data-index)="([^"]+)"', html):
        if href == SOURCE or name == "404.html" and href == BASE:
            continue
        if href.startswith("https:"):
            check_source_link(name, href)
            continue
        if href.startswith("/"):
            raise ValueError(f"root-relative link on {name}: {href}")
        path, _, fragment = href.partition("#")
        path = path.partition("?")[0]
        target = posixpath.normpath(posixpath.join(posixpath.dirname(name), path)) if path else name
        if path.endswith("/"):
            target = posixpath.normpath(target + "/index.html")
        if target not in files or fragment and f'id="{fragment}"' not in files[target]:
            raise ValueError(f"dead link on {name}: {href}")


def check_commands(name, html, commands):
    for kind, code in re.findall(r'<pre class="([^"]+)"><code>(.*?)</code></pre>', html, re.S):
        if kind in ("sh", "sh reject"):
            for line in unescape(code).splitlines():
                if line not in commands:
                    raise ValueError(f"untested command on {name}: {line}")
    for line in re.findall(r"<code>((?:noctium|docker|curl|git|npm|cargo) [^<\n]+)</code>", html):
        if unescape(line) not in commands:
            raise ValueError(f"untested command on {name}: {line}")


def check_script(name, html):
    if name == "404.html":
        allowed = 0
    else:
        allowed = len(SCRIPT.findall(html))
        if allowed != 1:
            raise ValueError(f"missing site script on {name}")
    if html.count("<script") != allowed or re.search(r"<[^>]+\son\w+\s*=", html):
        raise ValueError(f"unexpected script on {name}")
    for tag in re.findall(r"<\w[^>]*\shidden[^>]*>", html):
        if not any(control in tag for control in CONTROLS):
            raise ValueError(f"text needs a script on {name}: {tag}")


def validate(files, commands, counts):
    for name in [*OLD_FILES, *(f"{page}/{file}" for page in OLD_PAGES for file in ("index.html", "index.md.txt"))]:
        if name not in files:
            raise ValueError(f"missing published address: {name}")
    for name, content in files.items():
        if name.endswith(".html"):
            check_wording(name, content, counts)
            check_links(name, content, files)
            check_commands(name, content, commands)
            check_script(name, content)
            if len(content.encode()) > PAGE_LIMIT:
                raise ValueError(f"heavy page: {name}")
        elif name.endswith((".css", ".js")):
            if match := REMOTE.search(content):
                raise ValueError(f"network or tracking code in {name}: {match[0]}")
            if name.endswith(".css") and "/*" in content:
                raise ValueError(f"comment in {name}")
            for asset in re.findall(r"url\(([^)]+)\)", content):
                if f"assets/{asset}" not in files:
                    raise ValueError(f"missing asset in {name}: {asset}")
    weight = sum(len(data if isinstance(data := files[name], bytes) else data.encode()) for name in HOME_FILES)
    if weight > HOME_LIMIT:
        raise ValueError(f"heavy home page: {weight} bytes")


def search_index(pages):
    words = {name: " ".join(sorted(set(re.findall(r"\w[\w.-]*\w", f"{PAGES[name][0]} {page}".lower()))))
             for name, page in pages.items() if name != "index"}
    return f"globalThis.searchTerms = {json.dumps(words, ensure_ascii=False)}\n"


def assets():
    text = (".css", ".js", ".svg", ".txt")
    return {f"assets/{path.name}": path.read_text() if path.suffix in text else path.read_bytes()
            for path in [*sorted((SITE / "assets").iterdir()), *PICTURES]}


def render(counts=None):
    if subprocess.check_output(["pandoc", "--version"], text=True).splitlines()[0] != "pandoc 3.9.0.2":
        raise ValueError("expected pandoc 3.9.0.2")
    if counts is None:
        counts = native_counts()
    pages, commands = sources(counts)
    rows = register()
    claims_by_page = {name: claims(name, rows) for name in pages}
    selected = set().union(*claims_by_page.values())
    files = assets()
    linked = {name: page if name == "index" else relink(page, name) for name, page in pages.items()}
    files["assets/search.js"] = search_index(
        {name: re.sub(r"\]\([^)]+\)", "]", page) for name, page in linked.items()})
    versions = {key: fingerprint(files[f"assets/{name}"])[:8]
                for key, name in (("css", "main.css"), ("js", "site.js"), ("index", "search.js"))}
    listing = [f"# Noctium\n\n{STATUS}. {NOTICE}.\nRead guarantees and limits before you rely on a result.\n"]
    for name, page in linked.items():
        if name == "index":
            files["index.html"] = layout(name, page, claims_by_page[name], versions)
            continue
        body = markdown(page)
        if name == "guarantees":
            body += status_table(rows, selected)
        files[f"{name}/index.html"] = layout(name, body, claims_by_page[name], versions)
        files[f"{name}/index.md.txt"] = page.replace("](../", f"]({BASE}")
        listing.append(f"- [{PAGES[name][0]}]({BASE}{name}/index.md.txt)")
    files["llms.txt"] = "\n".join(listing) + "\n"
    files["LICENSE.txt"] = (ROOT / "LICENSE").read_text()
    files["FirstProof.lean"] = (SITE / "FirstProof.lean").read_text()
    files["404.html"] = (SITE / "404.html").read_text()
    validate(files, commands, counts)
    return files


def digests(files):
    record = {}
    for name, content in files.items():
        if name == "assets/search.js":
            continue
        if name.endswith(".html"):
            shell = re.findall(r'<pre class="sh"><code>(.*?)</code></pre>', content, re.S)
            if shell:
                record[name + ".sh"] = fingerprint(json.dumps(shell))
            content = re.sub(r"\?v=\w+", "", content)
        record[name] = fingerprint(content)
    return record


def build():
    if (SITE / "native-counts.json").read_bytes() != (json.dumps(native_counts(), indent=2, sort_keys=True) + "\n").encode():
        raise ValueError("site counts differ from qualified rows")
    files = render()
    reviewed = json.loads((SITE / "reviewed.json").read_text())
    if changed := [unread(name, digest) for name, digest in digests(files).items() if reviewed.get(name) != digest]:
        raise ValueError("\n".join(changed))
    return files


def unread(name, digest):
    """Say what to do about a file that differs from its reviewed digest."""
    page = PAGES.get(name.split("/")[0])
    source = page[2] if page else "its source"
    if name.endswith(".sh"):
        problem, work = f"untested command change on {name.removesuffix('.sh')}", f"Run the commands of {source}"
    else:
        problem = f"claim without reviewed row on {name}" if name.endswith(".html") else f"unreviewed file: {name}"
        work = f"Read the change of {source}"
    return f'{problem}. {work}, then write "{name}": "{digest}" in site/reviewed.json'


def fingerprint(content):
    return hashlib.sha256(content if isinstance(content, bytes) else content.encode()).hexdigest()


if __name__ == "__main__":
    files = build()
    shutil.rmtree(OUTPUT, ignore_errors=True)
    for filename, content in files.items():
        path = OUTPUT / filename
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content if isinstance(content, bytes) else content.encode())
    count = sum(name.endswith(".html") for name in files)
    print(f"PASS {count} pages, addresses, capability rows, commands, wording, scripts and links in {OUTPUT}")
