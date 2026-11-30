"""Build Typechecker.lkt with Literate Kotlin, or check its extracted line count."""
import argparse
import os
from importlib.util import find_spec
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PAPER = HERE / "Typechecker.lkt"


def production_count(source):
    code, tests, _ = source.partition("\ndata Axioms(")
    if not tests:
        raise ValueError("Could not find the first test fixture")
    return sum(bool(line.strip()) and not line.startswith("import kotlin.test.") for line in code.splitlines())


def convert(directory, weave, jvm=False):
    sys.dont_write_bytecode = True
    checkout = Path(os.environ.get("LITERATE_KOTLIN_DIR", Path.home() / "air" / "Literate_Kotlin"))
    if checkout.is_dir():
        sys.path.insert(0, str(checkout))
    if find_spec("literate_kotlin") is None:
        sys.exit("Install Literate Kotlin or set LITERATE_KOTLIN_DIR to its checkout.")
    if find_spec("pygments") is None and shutil.which("kpsewhich"):
        minted = subprocess.check_output(["kpsewhich", "-format=texmfscripts", "latexminted.py"], text=True)
        sys.path.extend(map(str, Path(minted.strip()).parent.glob("pygments-*.whl")))
    from literate_kotlin.cli import convert as litkt

    litkt(PAPER, directory, extract_only=True)
    source = (directory / "Typechecker.kt").read_bytes()
    if source != (HERE / "Typechecker.kt").read_bytes():
        sys.exit("Typechecker.kt differs from the official extraction of Typechecker.lkt")
    count = production_count(source.decode())
    abstract = PAPER.read_text(encoding="utf-8").split(":::Abstract\n", 1)[1].split("\n:::", 1)[0]
    if f"in {count} non-empty lines of Kotlin" not in abstract:
        sys.exit(f"The abstract must report {count} non-empty production lines")
    if directory.resolve() != HERE:
        shutil.copyfile(HERE / "Helpers.kt", directory / "Helpers.kt")
    if jvm:
        from literate_kotlin.immutable import expand_defaults

        jvm_dir = directory / "jvm"
        litkt(PAPER, jvm_dir, extract_only=True, jvm_records=True)
        helpers, _ = expand_defaults((directory / "Helpers.kt").read_text(encoding="utf-8"))
        (jvm_dir / "Helpers.kt").write_text(helpers, encoding="utf-8")
    if weave:
        from literate_kotlin.document import parts
        from literate_kotlin.render import latex, compile_pdf, markdown

        md = markdown(parts(PAPER.read_text(encoding="utf-8")), typeset=True)
        tex = directory / "Typechecker.tex"
        tex.write_text(latex(md, directory, HERE), encoding="utf-8")
        compile_pdf(tex, HERE)
    print(f"Typechecker.kt matches Typechecker.lkt, {count} non-empty production lines")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--count", action="store_true")
    action.add_argument("--check", action="store_true")
    action.add_argument("--extract", type=Path, metavar="DIR")
    action.add_argument("--jvm", type=Path, metavar="DIR", help="also emit the JVM test projection in DIR/jvm")
    action.add_argument("--weave", type=Path, metavar="DIR")
    args = parser.parse_args()
    if args.count:
        print(production_count((HERE / "Typechecker.kt").read_text(encoding="utf-8")))
    elif args.check:
        with TemporaryDirectory() as out:
            convert(Path(out), False)
    else:
        convert(args.extract or args.weave or args.jvm, args.weave is not None, args.jvm is not None)
