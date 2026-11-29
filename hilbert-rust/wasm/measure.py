"""Measure the three texts produced by build.sh using the same line convention."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
print("WAT file             physical lines    functions    WASM bytes")
for name, binary in (("rust-baseline", "rust-baseline"), ("hilbert", "hilbert"),
                     ("hilbert-flat", "hilbert")):
    lines = (root / (name + ".wat")).read_bytes().splitlines()
    functions = sum(bool(re.match(rb"^\s*\(func\b", line)) for line in lines)
    size = (root / (binary + ".wasm")).stat().st_size
    print(f"{name + '.wat':20} {len(lines):14} {functions:12} {size:13}")
