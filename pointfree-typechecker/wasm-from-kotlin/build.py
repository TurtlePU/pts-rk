"""Extract the WAT listings, verify Kotlin quotations, or typeset the bilingual edition."""
import argparse
import os
import shutil
import subprocess
import sys
from pathlib import Path
from textwrap import dedent

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
PAPER = HERE / "HandCompile.lkt"


def listings(text):
    """Read the manuscript's four-tilde fences without interpreting their contents."""
    language = None
    source_seen = False
    for line in text.splitlines():
        if language is None:
            if line.startswith("@"):
                source_seen = True
            if line.startswith("~~~~"):
                language = line[4:]
                body = []
        elif line == "~~~~":
            if language == "wat" and not source_seen:
                raise ValueError("A WAT listing has no preceding Kotlin source")
            yield language, "\n".join(body)
            if language in ("literate-kotlin", "kotlin"):
                source_seen = True
            elif language == "wat":
                source_seen = False
            language = None
        else:
            body.append(line)
    if language is not None:
        raise ValueError("Unclosed listing of " + language)


def extract(text, directory):
    chunks = [body for lang, body in listings(text) if lang == "wat"]
    if not chunks:
        raise ValueError("No WAT listings")
    directory.mkdir(parents=True, exist_ok=True)
    output = directory / "pointfree.wat"
    output.write_bytes(("\n\n".join(chunks) + "\n").encode())
    print(f"{len(chunks)} paired WAT listings, {len(output.read_bytes().splitlines())} lines")
    return output


def check(text):
    sys.path.insert(0, str(PARENT))
    from literate import load_extractor
    load_extractor()
    from literate_kotlin.document import parts

    manuscript = (PARENT / "typechecker.lkt").read_text(encoding="utf-8")
    declarations = (b.text.rstrip("\n") for b, _ in parts(manuscript) if b.kind == "code")
    originals = {"literate-kotlin": "\n\n".join(declarations).splitlines(),
                 "kotlin": (PARENT / "helpers.kt").read_text(encoding="utf-8").splitlines()}
    count = 0
    chunks = []
    for lang, body in listings(text):
        if lang == "wat":
            chunks.append(body)
        if lang in originals:
            original = originals[lang]
            body = body.rstrip("\n")
            length = len(body.splitlines())
            def excerpt(i):
                return dedent("\n".join(line.removeprefix("@") for line in original[i:i + length]))
            if not any(excerpt(i) == body for i in range(len(original) - length + 1)):
                raise ValueError("Quoted Kotlin differs from its original:\n" + body)
            count += 1
    if ("\n\n".join(chunks) + "\n").encode() != (HERE / "pointfree.wat").read_bytes():
        raise ValueError("Distributed pointfree.wat differs from the manuscript")
    print(f"{count} checked Kotlin excerpts and {len(chunks)} WAT listings")


def weave(text, directory):
    sys.dont_write_bytecode = True
    sys.path.insert(0, os.environ.get("LITERATE_KOTLIN_DIR", str(Path.home() / "air/Literate_Kotlin")))
    from literate_kotlin.document import parts
    from literate_kotlin.render import LEXERS, compile_pdf, latex, markdown
    from pygments.lexer import inherit
    from pygments.lexers.webassembly import WatLexer
    from pygments.token import Name

    class ModuleLexer(WatLexer):
        tokens = {"root": [(r"memory\.(copy|fill)\b", Name.Builtin), inherit]}

        def __init__(self, **options):
            super().__init__(**options)
            self.add_filter("raiseonerror")

    LEXERS["wat"] = ModuleLexer
    extract(text, directory)
    tex = directory / "HandCompile.tex"
    tex.write_text(latex(markdown(parts(text), typeset=True), directory, HERE), encoding="utf-8")
    os.environ["TEXINPUTS"] = str(PARENT) + os.pathsep + os.environ.get("TEXINPUTS", "")
    compile_pdf(tex, HERE)
    pdf = tex.with_suffix(".pdf")
    subprocess.run(["texlua", PARENT / "check-references.lua", pdf, PAPER,
                    PARENT / "references.bib"], check=True)
    recovered = directory / "attachments"
    recovered.mkdir(exist_ok=True)
    subprocess.run(["texlua", PARENT / "extract-pdf.lua", pdf, recovered, "comparison"], check=True)
    for name in ("HandCompile.lkt", "pointfree.wat"):
        if (recovered / name).read_bytes() != (HERE / name).read_bytes():
            raise ValueError("Changed PDF attachment: " + name)
    shutil.copyfile(pdf, HERE / pdf.name)
    print(HERE / pdf.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["check", "extract", "pdf"])
    parser.add_argument("directory", type=Path, nargs="?", help="output directory for extract or pdf")
    args = parser.parse_args()
    source = PAPER.read_text(encoding="utf-8")
    if args.action == "check":
        check(source)
    elif args.directory is None:
        parser.error("supply an output directory")
    elif args.action == "extract":
        extract(source, args.directory)
    else:
        check(source)
        weave(source, args.directory.resolve())
