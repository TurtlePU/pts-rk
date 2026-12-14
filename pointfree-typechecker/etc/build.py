"""Extract, measure and typeset the pointfree checker."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
kit = Path(os.environ.get("LITERATE_KOTLIN_DIR", Path.home() / "air/Literate_Kotlin"))
if kit.is_dir():
    sys.path.insert(0, str(kit))
try:
    import pygments
except ModuleNotFoundError:
    minted = subprocess.check_output(["kpsewhich", "-format=texmfscripts", "latexminted.py"], text=True)
    sys.path.extend(str(p) for p in Path(minted.strip()).parent.glob("pygments-*.whl"))

from literate_kotlin.cli import convert
from literate_kotlin.document import parts
from literate_kotlin.overlays import Overlay, Sources, contents, overlays
from literate_kotlin.paper import weave
from literate_kotlin.render import hybrid, markdown
from literate_kotlin.source_pdf import write_source_pdf

root = Path(__file__).resolve().parents[1]
paper = root / "typechecker.lkt"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("action", choices=["jvm", "extract", "measure", "paper", "prose"])
parser.add_argument("output", nargs="?", type=Path)
args = parser.parse_args()
if args.action in {"jvm", "extract"} and not args.output:
    parser.error("supply an output directory for extraction")
source = paper.read_text(encoding="utf-8")
for i, line in enumerate(source.splitlines(), 1):
    if len(line.expandtabs()) > 90:
        sys.exit(f"{paper.name}:{i} exceeds 90 columns")
entries = parts(source)

def words(node):
    """Count visible Markdown words. Each inline code span counts as one."""
    if isinstance(node, list):
        return sum(words(child) for child in node)
    if not isinstance(node, dict):
        return 0
    kind, content = node.get("t"), node.get("c")
    if kind == "Str":
        return int(any(char.isalnum() for char in content))
    if kind == "Code":
        return 1
    if kind in {"Math", "Cite", "CodeBlock", "RawBlock", "RawInline"}:
        return 0
    return words(content)

def prose_blocks(chunks):
    text = hybrid("\n\n".join(chunks), [])
    output = subprocess.check_output(["pandoc", "-f", "markdown+raw_tex+raw_attribute",
                                      "-t", "json"], input=text, text=True)
    return json.loads(output)["blocks"]

def exposition(entries):
    main, appendix = [], []
    for block, _ in entries:
        if block.kind == "prose":
            for piece in overlays(block.text):
                if isinstance(piece, Overlay):
                    appendix.extend(p for p in contents(piece.body) if isinstance(p, str))
                else:
                    main.append(piece)
    blocks = prose_blocks(main)
    section = core = 0
    for block in blocks:
        if block["t"] == "Header" and block["c"][0] == 1:
            section += 1
        if 1 <= section <= 4:
            core += words(block)
    return words(blocks), core, words(prose_blocks(appendix))

if args.action == "prose":
    print("Edition\tMain text\tSections 1–4\tWasm appendix prose")
    with TemporaryDirectory(prefix="pointfree-comparison-") as directory:
        reference = Path(directory) / "66-scheme"
        subprocess.run(["bash", root.parent / "tools/pointfree-reference.sh", reference], check=True)
        for edition in (reference, root):
            document = parts((edition / "typechecker.lkt").read_text(encoding="utf-8"))
            print(edition.name, *exposition(document), sep="\t")
    sys.exit(0)

def counts():
    count = 0
    for block, implementation in entries:
        if block.kind != "code":
            continue
        if block.text.startswith("@example module"):
            break
        count += sum(bool(line.strip()) and line.strip() != "@import kotlin.test.*"
                     for line in block.text.splitlines())
    return count

with TemporaryDirectory(prefix="telescope-build-") as tmp:
    out = args.output.resolve() if args.output else Path(tmp)
    out.mkdir(parents=True, exist_ok=True)
    convert(paper, out, extract_only=True, jvm_records=args.action == "jvm")
    if args.action == "jvm":
        sys.exit(0)
    sources = Sources(root)
    markdown(entries, sources=sources)
    wat = sources.complete("wat")
    if wat != (root / "typechecker.wat").read_bytes():
        sys.exit("The appendix did not recover the complete WAT module")
    (out / "typechecker.wat").write_bytes(wat)
    if args.action == "extract":
        sys.exit(0)
    binary = out / "typechecker.wasm"
    subprocess.run(["wat2wasm", str(out / "typechecker.wat"), "-o", str(binary)], check=True)
    subprocess.run(["wasm-validate", str(binary)], check=True)
    lkt_lines = counts()
    wat_lines = sum(bool(line.strip()) for line in wat.splitlines())
    byte_count = binary.stat().st_size
    extracted = (out / "typechecker.kt").read_text().split("internal class TypecheckerTest")[0]
    kt_lines = sum(bool(line.strip()) and line != "import kotlin.test.*" for line in extracted.splitlines())
    print(f"{lkt_lines} Literate Kotlin lines, {kt_lines} extracted Kotlin lines, "
          f"{wat_lines} WAT lines, {byte_count} Wasm bytes", flush=True)
    if args.action == "measure":
        sys.exit(0)
    abstract = source.split(":::Abstract\n", 1)[1].split("\n:::", 1)[0]
    figures = (f"{lkt_lines} non-empty lines of Literate Kotlin",
               f"{wat_lines} non-empty WAT lines assemble to {byte_count:,} bytes")
    abstract = " ".join(abstract.split())
    for figure in figures:
        if figure not in abstract:
            sys.exit(f"Update the abstract to report {figure}")
    shutil.copyfile(out / "typechecker.kt", root / "etc/typechecker.kt")
    os.environ["TEXINPUTS"] = os.pathsep.join([str(root / "etc"),
                                               os.environ.get("TEXINPUTS", "")])
    weave(entries, out / "typechecker.tex", root, manuscript=paper)
    listing = write_source_pdf(paper, out)
    subprocess.run(["texlua", str(root / "etc/check-overlays.lua"), str(out / "typechecker.pdf"),
                    str(paper)], check=True)
    subprocess.run(["texlua", str(root / "etc/check-references.lua"), str(out / "typechecker.pdf"),
                    str(paper), str(root / "etc/references.bib")], check=True)
    attachments = out / "attachments"
    attachments.mkdir(exist_ok=True)
    subprocess.run(["texlua", str(root / "etc/extract-pdf.lua"), str(out / "typechecker.pdf"),
                    str(attachments)], check=True)
    for name in ("typechecker.lkt", "typechecker.wat", "etc/typechecker.kt", "etc/helpers.kt", "etc/preamble.tex"):
        if (attachments / name).read_bytes() != (root / name).read_bytes():
            sys.exit(f"Attached source differs: {name}")
    shutil.copyfile(out / "typechecker.pdf", root / "typechecker.pdf")
    shutil.copyfile(listing, root / "typechecker.listing.pdf")
    shutil.copyfile(binary, root / "typechecker.wasm")
