"""Typeset the compiler's literate Kotlin modules beside their sources."""
import os
from pathlib import Path
from shutil import copyfile
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, os.environ.get("LITERATE_KOTLIN_DIR", str(Path.home() / "air/Literate_Kotlin")))
from literate_kotlin.document import parts
from literate_kotlin.overlays import Sources
from literate_kotlin.paper import weave
from literate_kotlin.render import markdown


def build(source, work):
    entries = parts(source.read_text(encoding="utf-8"), paper=True)
    sources = Sources(source.parent)
    markdown(entries, sources=sources)
    if sources.complete("wat") != source.with_suffix(".wat").read_bytes():
        raise ValueError(f"{source.name}: the literate WAT ranges differ from the module")

    work.mkdir()
    tex = work / source.with_suffix(".tex").name
    weave(entries, tex, source.parent, manuscript=source)
    pdf = tex.with_suffix(".pdf")
    checker = source.parent.parent / "normsubst-typechecker/etc/check-overlays.lua"
    run(["texlua", checker, pdf, source], check=True)
    return pdf


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    with TemporaryDirectory(prefix="mm0-module-pdfs-") as directory:
        work = Path(directory)
        pdfs = []
        for source in sorted(root.glob("*.lkt")):
            print(f"Typesetting {source.name}", flush=True)
            pdfs.append(build(source, work / source.stem))
        for pdf in pdfs:
            copyfile(pdf, root / pdf.name)
