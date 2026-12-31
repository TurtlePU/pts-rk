#!/usr/bin/env bash
# Fresh recursive verification of the manuscript's Rocq development.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd -P)"
toolchain="${DIRECT_R_LOCAL_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/pts-rk-ci}"
if [[ -d "$toolchain/opam" && -z "${OPAMROOT:-}${OPAMSWITCH:-}" ]]; then
  export OPAMROOT="$toolchain/opam" OPAMSWITCH="${DIRECT_R_LOCAL_SWITCH:-pts-rk-ci}"
fi
export PATH="$toolchain/bin:$PATH"
proof_dir="$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-explicit-audit.XXXXXXXX")"
proof_dir="$(cd "$proof_dir" && pwd -P)"
echo "Verification logs: $proof_dir"
cd "$root"
stage() {
  local name="$1" status=0
  shift
  printf '%q ' "$@" > "$proof_dir/$name.command"
  printf '\n' >> "$proof_dir/$name.command"
  date -u '+%FT%TZ' > "$proof_dir/$name.start"
  "$@" > "$proof_dir/$name.log" 2>&1 || status=$?
  printf '%s\n' "$status" > "$proof_dir/$name.exit"
  date -u '+%FT%TZ' > "$proof_dir/$name.end"
  if (( status )); then tail -40 "$proof_dir/$name.log"; return "$status"; fi
  echo "$name passed"
}
pristine=92e3e26ea5e4382ed596ae8bf8ca9538fe0f7f16
stage versions opam list --installed --short --columns=name,version rocq-core ocaml-base-compiler dune rocq-equations rocq-stdlib
stage archive git archive --format=tar -o "$proof_dir/upstream.tar" "$pristine" dune-project theories
mkdir "$proof_dir/upstream"
stage unpack tar -xf "$proof_dir/upstream.tar" -C "$proof_dir/upstream"
build=(opam exec -- dune build -j "${DIRECT_R_JOBS:-1}" --cache=disabled --display=short --no-buffer)
kernel=(opam exec -- rocq check -bytecode-compiler yes -o)
stage upstream-build "${build[@]}" --root "$proof_dir/upstream" --build-dir "$proof_dir/baseline" theories/Ranks.vo
stage upstream-kernel "${kernel[@]}" -Q "$proof_dir/baseline/default/theories" PTSrk PTSrk.Ranks
targets=(@theories/ExplicitPTS/audit)
libraries=(PTSrk.ExplicitPTS.Audit)
for source in theories/ExplicitPTS/research/*.v; do
  targets+=("${source%.v}.vo")
  module="${source##*/}"
  libraries+=("PTSrk.ExplicitPTS.research.${module%.v}")
done
stage build "${build[@]}" --root "$root" --build-dir "$proof_dir/build" "${targets[@]}"
stage kernel "${kernel[@]}" -Q "$proof_dir/build/default/theories" PTSrk "${libraries[@]}"
for check in upstream-kernel kernel; do
  sed -n '/^CONTEXT SUMMARY/,$p' "$proof_dir/$check.log" > "$proof_dir/$check.context"
  test -s "$proof_dir/$check.context"
done
stage assumptions diff -u "$proof_dir/upstream-kernel.context" "$proof_dir/kernel.context"
stage coverage python3 - "$root" "$proof_dir" <<'PY'
from pathlib import Path
from hashlib import sha256
import re
import sys
root, evidence = map(Path, sys.argv[1:])
src = root / 'theories' / 'ExplicitPTS'
built = evidence / 'build' / 'default' / 'theories' / 'ExplicitPTS'
log = (evidence / 'kernel.log').read_text()
reports = re.findall(r'^Print Assumptions (\w+)\.(\w+)\.$', (src / 'Audit.v').read_text(), re.M)
assert reports
research = sorted((src / 'research').glob('*.v'))
for path in sorted(src.glob('*.v')) + research:
    relative = path.relative_to(src)
    module = '.'.join(relative.with_suffix('').parts)
    assert path.read_bytes() == (built / relative).read_bytes(), path
    assert f'Checking library: PTSrk.ExplicitPTS.{module}\n' in log, path
    print(sha256(path.read_bytes()).hexdigest(), relative)
    if relative.parent == Path('research'):
        reports.extend((module, name) for name in
                       re.findall(r'^Print Assumptions (\w+)\.$', path.read_text(), re.M))
for module, decl in reports:
    assert f'checking cst:PTSrk.ExplicitPTS.{module}.{decl}\n' in log, (module, decl)
count = (evidence / 'build.log').read_text().count('Closed under the global context')
# The upstream Ranks file also prints one report during the fresh build.
assert count == len(reports) + (evidence / 'upstream-build.log').read_text().count('Closed under the global context'), count
print(len(reports), 'named declarations closed')
print(log.count('Checking library:'), 'libraries recursively checked')
PY
cat "$proof_dir/coverage.log"
