#!/usr/bin/env bash
# Generate the 52-rule view and check universal P4/P5 and K12/K14 derivations without sortP1/sortK2p/sortK2l.
set -euo pipefail
note_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
compiler=${MM0_RS:-mm0-rs}
checker=${MM0_C:-mm0-c}
for tool in "$compiler" "$checker"; do
  command -v "$tool" >/dev/null || { printf 'Missing MM0 tool: %s\n' "$tool" >&2; exit 127; }
done
build_dir=$(mktemp -d /tmp/pts-rk-combinatory-mm0-compact.XXXXXX)
printf 'Compact MM0 verification directory: %s\n' "$build_dir"
shasum -a 256 "$note_dir/CombinatoryPTS-rk.mm0" \
  "$note_dir/CombinatoryPTS-rk-compact.mm1" "$note_dir/check-mm0-compact.sh" > "$build_dir/sources.sha256"
python3 - "$note_dir" "$build_dir" <<'PY'
from pathlib import Path
import re, sys
src, out = map(Path, sys.argv[1:])
spec = (src / 'CombinatoryPTS-rk.mm0').read_text()
# Only these three named rows are removed. All computational and Hilbert rules remain literal.
pattern = r'axiom (?:sortP1|sortK2p|sortK2l)\b[^;]*;\n'
assert len(re.findall(pattern, spec)) == 3
compact = re.sub(pattern, '', spec)
names = lambda s: re.findall(r'^axiom (\w+)\b', s, re.M)
assert len(names(spec)) == 55 and len(names(compact)) == 52
assert names(compact) == [n for n in names(spec) if n not in ['sortP1','sortK2p','sortK2l']]
compact = compact.replace('the 65-shape Hilbert theory', 'the 61-shape Hilbert theory')
compact = compact.replace('Exactly 65 named shapes (some numerical instances coincide); K13 is omitted.',
                          'Exactly 61 named shapes; K13 and the derived P4/P5 and K12/K14 are omitted.')
(out / 'CombinatoryPTS-rk-compact.mm0').write_text(compact)
(out / 'CombinatoryPTS-rk-compact.mm1').write_bytes((src / 'CombinatoryPTS-rk-compact.mm1').read_bytes())
(out / 'axiom-names.txt').write_text('\n'.join(names(compact)) + '\n')
PY
run_stage() {
  local label=$1
  shift
  printf '%q ' "$@" >> "$build_dir/commands.txt"
  printf '\n' >> "$build_dir/commands.txt"
  if "$@" > "$build_dir/$label.log" 2>&1; then
    printf '%s\t0\n' "$label" >> "$build_dir/status.tsv"
    printf 'PASS %s\n' "$label"
  else
    local code=$?
    printf '%s\t%s\n' "$label" "$code" >> "$build_dir/status.tsv"
    tail -60 "$build_dir/$label.log"
    exit "$code"
  fi
}
date -u '+%Y-%m-%d %H:%M:%S UTC' > "$build_dir/started.txt"
"$compiler" --version > "$build_dir/versions.log"
spec="$build_dir/CombinatoryPTS-rk-compact.mm0"
run_stage compile-spec "$compiler" compile -W "$spec" "$build_dir/spec.mmb"
run_stage check-spec "$checker" "$build_dir/spec.mmb" < "$spec"
run_stage compile-derived "$compiler" compile -W "$build_dir/CombinatoryPTS-rk-compact.mm1" "$build_dir/derived.mmb"
run_stage check-derived "$checker" "$build_dir/derived.mmb" < "$spec"
shasum -a 256 -c "$build_dir/sources.sha256" > "$build_dir/source-stability.log"
date -u '+%Y-%m-%d %H:%M:%S UTC' > "$build_dir/finished.txt"
printf 'PASS: 52-rule view and universal derived P4/P5 and K12/K14 proofs independently checked.\n'
