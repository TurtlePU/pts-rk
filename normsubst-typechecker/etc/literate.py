"""Extract or typeset the normalizing-substitution manuscript with Literate Kotlin."""
import argparse
import os
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
checkout = Path(os.environ.get("LITERATE_KOTLIN_DIR", Path.home() / "air/Literate_Kotlin"))
if checkout.is_dir():
    sys.path.insert(0, str(checkout))

from literate_kotlin.cli import convert
from literate_kotlin.document import parts
from literate_kotlin.overlays import Sources
from literate_kotlin.paper import weave
from literate_kotlin.render import markdown
from literate_kotlin.source_pdf import write_source_pdf

root = Path(__file__).resolve().parents[1]
manuscript = root / "typechecker.lkt"
parser = argparse.ArgumentParser(description=__doc__)
action = parser.add_mutually_exclusive_group(required=True)
for command in ("extract", "jvm", "weave"):
    action.add_argument("--" + command, type=Path, metavar="DIR")
action.add_argument("--listing", nargs="?", const=root, type=Path, metavar="DIR")
args = parser.parse_args()
out = (args.extract or args.jvm or args.weave or args.listing).resolve()
out.mkdir(parents=True, exist_ok=True)
text = manuscript.read_text(encoding="utf-8")
for i, line in enumerate(text.splitlines(), 1):
    if len(line.expandtabs()) > 90:
        sys.exit(f"{manuscript.name}:{i}: line exceeds 90 columns")
if args.listing:
    with TemporaryDirectory(dir=out) as tmp:
        print(write_source_pdf(manuscript, Path(tmp)).replace(out / "typechecker.listing.pdf"))
else:
    convert(manuscript, out, extract_only=True, jvm_records=bool(args.jvm))
    # Project named inline lambdas that the pinned tangler leaves in surface syntax.
    kotlin = out / "typechecker.kt"
    code = kotlin.read_text(encoding="utf-8")
    code = re.sub(r"(?<=\)) fun\((\w+(?:, \w+)*)\) \{ ", r" { \1 -> ", code)
    kotlin.write_text(code, encoding="utf-8")
    if not args.jvm:
        core, tests, _ = code.partition("\ninternal class TypecheckerTest")
        count = sum(bool(line.strip()) and line != "import kotlin.test.*" for line in core.splitlines())
        abstract = text.split(":::Abstract\n", 1)[1].split("\n:::", 1)[0]
        if not tests or f"{count} non-empty lines of Kotlin" not in " ".join(abstract.split()):
            sys.exit(f"The abstract should report {count} non-empty lines of Kotlin")
    entries = parts(text)
    sources = Sources(root)
    markdown(entries, sources=sources)
    (out / "typechecker.wat").write_bytes(sources.complete("wat"))
    if args.weave:
        weave(entries, out / "typechecker.tex", root, manuscript=manuscript)
