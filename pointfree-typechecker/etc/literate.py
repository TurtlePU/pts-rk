"""Build typechecker.lkt with Literate Kotlin, or check its extracted line count."""
import argparse
import os
from importlib.util import find_spec
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent / "typechecker.lkt"
LISTING_DIR = PAPER.parent.parent / "typechecker"


def production_count(source):
    code, examples, _ = source.partition("\ninternal class TypecheckerTest")
    if not examples:
        raise ValueError("Could not find the first example module")
    example_imports = {"import kotlin.test.*", "import okio.ByteString.Companion.encodeUtf8"}
    return sum(bool(line.strip()) and line not in example_imports for line in code.splitlines())


def load_extractor():
    sys.dont_write_bytecode = True
    checkout = Path(os.environ.get("LITERATE_KOTLIN_DIR", Path.home() / "air" / "Literate_Kotlin"))
    if checkout.is_dir():
        sys.path.insert(0, str(checkout))
    if find_spec("literate_kotlin") is None:
        sys.exit("Install Literate Kotlin or set LITERATE_KOTLIN_DIR to its checkout.")
    if find_spec("pygments") is None and shutil.which("kpsewhich"):
        minted = subprocess.check_output(["kpsewhich", "-format=texmfscripts", "latexminted.py"], text=True)
        sys.path.extend(map(str, Path(minted.strip()).parent.glob("pygments-*.whl")))


def extract_wat(manuscript, destination):
    from literate_kotlin.document import parts
    from literate_kotlin.overlays import Sources
    from literate_kotlin.render import markdown

    sources = Sources(manuscript.parent)
    markdown(parts(manuscript.read_text(encoding="utf-8")), sources=sources)
    module = sources.complete("wat")
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(module)


def write_listing(directory):
    from literate_kotlin.source_pdf import write_source_pdf

    # The former etc destination and the link beside the paper share one published PDF.
    if directory.resolve() in (HERE, PAPER.parent):
        directory = LISTING_DIR
    directory.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=directory) as work:
        pdf = write_source_pdf(PAPER, Path(work))
        return pdf.replace(directory / "typechecker.listing.pdf")


def convert(directory, weave, jvm=False):
    from literate_kotlin.cli import convert as litkt

    manuscript = PAPER.read_text(encoding="utf-8")
    for number, line in enumerate(manuscript.splitlines(), 1):
        width = len(line.expandtabs())
        if width > 90:
            sys.exit(f"{PAPER.name}:{number}: {width} columns (maximum 90)")
    litkt(PAPER, directory, extract_only=True)
    source = (directory / "typechecker.kt").read_bytes()
    if source != (HERE / "typechecker.kt").read_bytes():
        sys.exit("typechecker.kt differs from the official extraction of typechecker.lkt")
    count = production_count(source.decode())
    abstract = manuscript.split(":::Abstract\n", 1)[1].split("\n:::", 1)[0]
    if f"in {count} non-empty lines of Kotlin" not in " ".join(abstract.split()):
        sys.exit(f"The abstract must report {count} non-empty production lines")
    if directory.resolve() != HERE:
        shutil.copyfile(HERE / "helpers.kt", directory / "helpers.kt")
    extract_wat(PAPER, directory / "typechecker.wat")
    if jvm:
        from literate_kotlin.immutable import expand_defaults

        jvm_dir = directory / "jvm"
        litkt(PAPER, jvm_dir, extract_only=True, jvm_records=True)
        helpers, _ = expand_defaults((directory / "helpers.kt").read_text(encoding="utf-8"))
        (jvm_dir / "helpers.kt").write_text(helpers, encoding="utf-8")
    if weave:
        from literate_kotlin.document import parts
        from literate_kotlin.paper import weave as weave_paper

        weave_paper(parts(manuscript), directory / "typechecker.tex",
                    PAPER.parent, manuscript=PAPER)
        write_listing(directory)
    print(f"typechecker.kt matches typechecker.lkt, {count} non-empty production lines")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--count", action="store_true")
    action.add_argument("--check", action="store_true")
    action.add_argument("--extract", type=Path, metavar="DIR")
    action.add_argument("--jvm", type=Path, metavar="DIR", help="also emit the executable JVM projection in DIR/jvm")
    action.add_argument("--weave", type=Path, metavar="DIR")
    action.add_argument("--listing", type=Path, nargs="?", const=LISTING_DIR, metavar="DIR",
                        help="build the numbered source PDF (default: the repository's typechecker directory)")
    action.add_argument("--wat", type=Path, metavar="FILE", help="assemble the imported WAT source ranges")
    parser.add_argument("--source", type=Path, metavar="LKT", help="read --wat ranges from this manuscript")
    args = parser.parse_args()
    if args.source and not args.wat:
        parser.error("--source accompanies --wat")
    if not args.count:
        load_extractor()
    if args.count:
        print(production_count((HERE / "typechecker.kt").read_text(encoding="utf-8")))
    elif args.listing:
        print(write_listing(args.listing))
    elif args.wat:
        extract_wat(args.source or PAPER, args.wat)
    elif args.check:
        with TemporaryDirectory() as out:
            convert(Path(out), False)
    else:
        convert(args.extract or args.weave or args.jvm, args.weave is not None, args.jvm is not None)
