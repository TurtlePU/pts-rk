"""Generate the manuscript's local, declaration-addressable Rocq companion."""
from html import escape
from pathlib import Path
import re

paper = Path(__file__).resolve().parents[1]
src = paper.parent / "theories" / "ExplicitPTS"
audit = set(re.findall(r"^Print Assumptions (\w+\.\w+)\.", (src / "Audit.v").read_text(), re.M))
research = sorted((src / "research").glob("*.v"))
for path in research:
    local_reports = re.findall(r"^Print Assumptions (\w+)\.$", path.read_text(), re.M)
    audit.update(f"{path.stem}.{name}" for name in local_reports)
declaration = re.compile(r"^(?:Inductive|Record|Fixpoint|Definition|Lemma|Theorem|Corollary) (\w+)")
anchors = set()
sections = []
sources = sorted(src.glob("*.v")) + research
if len({path.stem for path in sources}) != len(sources):
    raise ValueError("Rocq companion requires distinct module names for its PDF anchors")
for path in sources:
    lines = []
    for line in path.read_text().splitlines():
        anchor = declaration.match(line)
        if anchor:
            name = f"{path.stem}.{anchor[1]}"
            anchors.add(name)
            lines.append(f'<span id="{name}">{escape(line)}</span>')
        else:
            lines.append(escape(line))
    source = f"../theories/ExplicitPTS/{path.relative_to(src).as_posix()}"
    sections.append(f'<h2 id="{path.stem}"><a href="{source}">{path.name}</a></h2>\n'
                    + '<pre>' + '\n'.join(lines) + '</pre>')
link = re.compile(r"[\\%]RocqLink\{(\w+\.\w+)\}")
claim = re.compile(r"^:::(?:Definition|Proposition|Lemma|Theorem|Corollary)\b.*$", re.M)
headings = {}
for stem in ("Explicit-PTS-rk-extended", "Explicit_PTSrk"):
    manuscript = (paper / f"{stem}.tex").read_text(encoding="utf-8")
    links = set(link.findall(manuscript))
    missing = links - (anchors & audit)
    if not links or missing:
        raise ValueError(f"{stem}: unresolved or unaudited Rocq references: {sorted(missing)}")
    for title in claim.findall(manuscript):
        endpoint = link.search(title)
        if not endpoint:
            raise ValueError(f"{stem}: formal statement lacks an audited heading link: {title}")
        label = re.search(r"\{#([\w-]+)\}\s*$", title)
        if label and headings.setdefault(label[1], endpoint[1]) != endpoint[1]:
            raise ValueError(f"{stem}: inconsistent Rocq endpoint for {label[1]}")
    print(f"{stem}: resolved {len(links)} references to audited Rocq declarations.")
html = """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>Explicit PTS-rk · Rocq sources</title>
<style>body{max-width:90ch;margin:2em auto;padding:0 1em;color:#20242a}
pre{overflow:auto;line-height:1.45}a{color:#1f4e79}span:target{background:#ffefb0}</style>
<h1>Explicit PTS-rk</h1><p>Rocq declarations linked from the
<a href="Explicit_PTSrk.pdf">main manuscript</a> and the
<a href="Explicit-PTS-rk-extended.pdf">extended manuscript</a>. Each filename opens the source in the checkout.</p>
""" + "\n".join(sections) + "\n</html>\n"
(paper / "rocq.html").write_text(html)
