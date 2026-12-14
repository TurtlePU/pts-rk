#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then echo 'Usage: bash build.sh OUTPUT_DIRECTORY' >&2; exit 2; fi
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
out=$(cd "$1" && pwd)
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
export PYTHONDONTWRITEBYTECODE=1
units=(compiler signature mmb nonbinding-signature nonbinding-mmb nonbinding binding-signature binding-mmb binding)
sources=()
for unit in "${units[@]}"; do
  python3 -m literate_kotlin.cli --extract-only --jvm-records -o "$out" "$here/$unit.lkt"
  python3 - "$here" "$unit" <<'PYTHON'
from pathlib import Path
import sys
from literate_kotlin.document import parts
from literate_kotlin.overlays import Sources
from literate_kotlin.render import markdown
root = Path(sys.argv[1])
unit = sys.argv[2]
sources = Sources(root)
markdown(parts((root / (unit + ".lkt")).read_text()), sources=sources)
if sources.complete("wat") != (root / (unit + ".wat")).read_bytes():
    sys.exit(f"{unit}: literate WAT ranges differ from the assembled module")
PYTHON
  "${WAT2WASM:-wat2wasm}" "$here/$unit.wat" -o "$out/$unit.wasm"
  sources+=("$out/$unit.kt")
done
# Keep the ZIP entries at the same DOS epoch in every build time zone.
"${KOTLINC:-kotlinc}" -J-Duser.timezone=UTC -Werror "${sources[@]}" "$here/Jvm.kt" -include-runtime -d "$out/compiler.jar"
stock="$here/../normsubst-typechecker/typechecker.wat"
"${WAT2WASM:-wat2wasm}" "$stock" -o "$out/checker.wasm"
python3 - "$stock" "$out/checker-bounded.wat" <<'PYTHON'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
memory = '  (memory (export "memory") 1)\n'
allocation = '(if (i32.eq (memory.grow (i32.sub (local.get $pages) (memory.size))) (i32.const -1))\n        (then unreachable))'
if source.count(memory) != 1 or source.count(allocation) != 1:
    sys.exit("The stock checker memory interface changed. Review the bounded adapter.")
source = source.replace(memory, '  (import "limits" "memory" (memory 1))\n'
    '  (import "limits" "allocationFailed" (func $allocationFailed))\n'
    '  (export "memory" (memory 0))\n')
source = source.replace(allocation, allocation.replace("(then unreachable)", "(then (call $allocationFailed) unreachable)"))
Path(sys.argv[2]).write_text(source)
PYTHON
"${WAT2WASM:-wat2wasm}" "$out/checker-bounded.wat" -o "$out/checker-bounded.wasm"
