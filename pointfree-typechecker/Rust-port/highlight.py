"""Typeset the extracted sources with one highlighted line per source line."""
from importlib.util import find_spec
from pathlib import Path
import subprocess
import sys

# Recent TeX Live distributions bundle Pygments with latexminted.
if find_spec("pygments") is None:
    script = subprocess.run(
        ["kpsewhich", "-format=texmfscripts", "latexminted.py"], stdout=subprocess.PIPE, text=True
    ).stdout.strip()
    if script:
        sys.path.extend(str(p) for p in Path(script).parent.glob("pygments-*.whl"))
    if find_spec("pygments") is None:
        sys.exit("Install Pygments 2.9 or later to highlight the paper's source listings.")

from pygments import highlight
from pygments.formatters import LatexFormatter
from pygments.lexer import inherit
from pygments.lexers import get_lexer_by_name
from pygments.lexers.webassembly import WatLexer
from pygments.style import Style
from pygments.token import Comment, Keyword, Name, Number, String


class PaperStyle(Style):
    styles = {
        Keyword: "bold #284e78", Name.Builtin: "#284e78",
        Name.Function: "#593d77", Name.Class: "#593d77", Name.Variable: "#593d77",
        String: "#874420", Number: "#7b314f",
        Comment: "italic #496659", String.Doc: "italic #496659",
    }


class WatWithBulkMemory(WatLexer):
    # Pygments 2.19's WAT instruction list predates these two bulk operations.
    tokens = {"root": [(r"memory\.(?:copy|fill)\b", Name.Builtin), inherit]}


formatter = LatexFormatter(style=PaperStyle, nowrap=True)
Path("listing-style.tex").write_text(formatter.get_style_defs(), encoding="utf-8")
languages = {".rs": "rust", ".table": "rust", ".mjs": "js"}
options = {"stripnl": False, "ensurenl": False}
for path in map(Path, sys.argv[1:]):
    if path.suffix == ".wat":
        lexer = WatWithBulkMemory(**options)
    else:
        lexer = get_lexer_by_name(languages[path.suffix], **options)
    lexer.add_filter("raiseonerror")
    source = path.read_text(encoding="utf-8")
    colored = highlight(source, lexer, formatter)
    if colored.count("\n") != source.count("\n"):
        raise ValueError(f"highlighting changed the line count of {path}")
    Path(f"{path}.pyg").write_text(colored, encoding="utf-8")
