"""Portable renderer for this manuscript's subset of the PTS-rk LaTeX.md syntax."""
from pathlib import Path
import argparse
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("stem", nargs="?", default="Explicit_PTSrk",
                    choices=("Explicit_PTSrk", "Explicit-PTS-rk-extended"))
stem = parser.parse_args().stem
source = (here / (stem + ".tex")).read_text(encoding="utf-8")
head, body = source.split("\n:::Abstract", 1)
body = ":::Abstract" + body
pre = (here / "tex" / "preamble.tex").read_text(encoding="utf-8")
pre = pre.replace(r"\documentclass[a4paper]{amsproc}",
    r"""\documentclass[a4paper]{amsproc}
\def\PortableBuild{1}
\makeatletter
\newdimen\markdownclass@dateskip
\let\markdownclass@dateprefix\@empty
\makeatother""")
def meta(key):
    return re.search("^" + key + ": (.*)$", head, re.M)[1]

people = re.findall(r"^- (.+):\n    orcid: (.+)\n    email: (.+)\n    affiliation:\n    - (.+)", head, re.M)
assert people
out = [head.splitlines()[0], pre, r"\title{" + meta("title") + "}",
       r"\date{" + meta("date") + "}", r"\subjclass[2020]{" + meta("msc2020") + "}",
       r"\hypersetup{pdfauthor={" + ", ".join(p[0] for p in people) + "}}",
       r"\renewcommand\Authsep{\protect\\}\renewcommand\Authand{\protect\\}\renewcommand\Authands{\protect\\}\affilsep=.3\affilsep"]
for i, (name, orcid, email, _) in enumerate(people, 1):
    out.append(r"\author[ ]{%s\raisebox{-0.45ex}{\scriptsize\orcidlink{%s}}\kern-0.4em\textsuperscript{%s} ‹\protect\href{mailto:%s}{\protect\nolinkurl{%s}}›}" % (name,orcid,i,email,email))
for i, (_,_,_,affiliation) in enumerate(people, 1):
    out.append(r"\affil[%d]{\small %s}" % (i,affiliation))
out.extend([r"\begin{document}", r"\maketitle"])
def convert(line):
    line = re.sub(r"%([A-Za-z]+)",r"\\\1",line)
    line = re.sub(r"\[@([a-z]+)\]", r"\\citep{\1}",line)
    line = re.sub(r"\^\[([^\[\]]+)\]",r"\\footnote{\1}",line)
    line = re.sub(r"<#([\w-]+)>",r"\\ref{\1}",line)
    line = re.sub(r"\*\*([^*]+)\*\*",r"\\textbf{\1}",line)
    return re.sub(r"\*([^*]+)\*",r"\\emph{\1}",line)
def label(value):
    return r"\label{" + value + "}" if value else ""
env = None
math = False
for line in body.splitlines():
    if line == "$$":
        out.append(r"\]" if math else r"\[")
        math = not math
    elif math:
        out.append(line)
    elif line == ":::":
        assert env
        out.append(r"\end{" + env + "}")
        env = None
    elif line.startswith(":::"):
        assert not env
        name, opt, ref = re.fullmatch(r":::(\w+)(\[.*\])?(?: \{#([\w-]+)\})?",line).groups()
        env = name.lower()
        out.append(r"\begin{"+env+"}"+(opt or "")+label(ref))
    elif line.startswith("#"):
        marks, title, ref = re.fullmatch(r"(##?) (.*?)(?: \{#([\w-]+)\})?",line).groups()
        cmd = "section" if marks == "#" else "subsection"
        out.append("\\"+cmd+"{"+convert(title)+"}"+label(ref))
    else:
        out.append(convert(line))
assert not env and not math
out.append(r"\end{document}")
build = here / "_build"
if stem == "Explicit-PTS-rk-extended":
    build = build / "extended"
build.mkdir(parents=True, exist_ok=True)
(build / "tex").mkdir(exist_ok=True)
for asset in ("disclosure.tex", "rocq-badge.pdf"):
    shutil.copyfile(here / "tex" / asset, build / "tex" / asset)
shutil.copyfile(here / "bibliography.bib",build / "bibliography.bib")
(build / (stem + ".tex")).write_text("\n".join(out)+"\n",encoding="utf-8")
def run(args):
    with (build / "build.log").open("a",encoding="utf-8") as log:
        proc = subprocess.run(args,cwd=build,stdout=log,stderr=subprocess.STDOUT)
    if proc.returncode:
        print((build / "build.log").read_text(errors="replace")[-2400:])
        sys.exit(proc.returncode)
(build / "build.log").write_text("")
tex = ["xelatex","-no-shell-escape","-halt-on-error","-interaction=nonstopmode",stem+".tex"]
run(tex)
run(["bibtex",stem])
for iteration in range(4):
    run(tex)
    log = (build / (stem + ".log")).read_text(errors="replace")
    if iteration and not re.search("Rerun to get|Label.s. may have changed|undefined references", log):
        break
else:
    raise RuntimeError("Cross-references failed to settle. See _build/build.log.")
for line in log.splitlines():
    if re.search("undefined|Missing character|Overfull|Rerun to get",line):
        print(line)
shutil.copyfile(build / (stem+".pdf"),here / (stem+".pdf"))
print(here / (stem+".pdf"))
