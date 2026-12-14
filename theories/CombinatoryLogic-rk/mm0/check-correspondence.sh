#!/usr/bin/env bash
# Check closed arithmetic original six-rule typing iff literal55/52 derivability.
# Native term/derivation encoding agreement is audited separately in Rocq.
set -euo pipefail
source_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
compiler=${MM0_RS:-mm0-rs}
checker=${MM0_C:-mm0-c}
for tool in "$compiler" "$checker"; do
  command -v "$tool" >/dev/null || { printf 'Missing MM0 tool: %s\n' "$tool" >&2; exit 127; }
done
work_dir=$(mktemp -d /tmp/pts-rk-mm0-correspondence.XXXXXX)
printf 'MM0 correspondence-slice verification: %s\n' "$work_dir"
python3 - "$source_dir" "$work_dir" <<'PY'
from pathlib import Path
import hashlib,json,re,shutil,sys
source,out=map(Path,sys.argv[1:])
pin=json.loads((source/'upstream/SOURCE.json').read_text())
assert pin['commit']=='0d414c0bfdaaeb7fea571895127abc1fa5a3d956'
for name,digest in pin['sha256'].items():
    assert hashlib.sha256((source/'upstream'/name).read_bytes()).hexdigest()==digest,name
paths=sorted(source.rglob('*.mm0'))+sorted(source.rglob('*.mm1'))
manifest={}
for p in paths:
    rel=p.relative_to(source)
    if rel.parts[0]!='upstream':
        code=re.sub(r'--[^\n]*','',p.read_text())
        assert not re.search(r'\baxiom\b|\bsorry\b|check-proofs|no-proofs',code),str(rel)
    target=out/'source'/rel;target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(p,target)
    manifest[str(rel)]=hashlib.sha256(p.read_bytes()).hexdigest()
(out/'source-hashes.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copyfile(source/'upstream/SOURCE.json',out/'upstream-pin.json')
PY
date -u '+%Y-%m-%d %H:%M:%S UTC' > "$work_dir/started.txt"
"$compiler" --version > "$work_dir/version.txt"
shasum -a 256 "$(command -v "$compiler")" "$(command -v "$checker")" > "$work_dir/tools.sha256"
run_stage() {
  local label=$1
  shift
  printf '%q ' "$@" >> "$work_dir/commands.txt"
  printf '\n' >> "$work_dir/commands.txt"
  if "$@" > "$work_dir/$label.log" 2>&1; then
    printf '%s\t0\n' "$label" >> "$work_dir/status.tsv"
  else
    local code=$?
    printf '%s\t%s\n' "$label" "$code" >> "$work_dir/status.tsv"
    cat "$work_dir/$label.log"
    exit "$code"
  fi
}
run_stage compile "$compiler" compile -W "$work_dir/source/MM0OriginalCompleteness.mm1" "$work_dir/proof.mmb"
run_stage join "$compiler" join "$work_dir/source/MM0OriginalCompleteness.mm0" "$work_dir/spec.mm0"
printf 'check stdin: %s\n' "$work_dir/spec.mm0" >> "$work_dir/commands.txt"
run_stage check "$checker" "$work_dir/proof.mmb" < "$work_dir/spec.mm0"
python3 - "$source_dir" "$work_dir" <<'PY'
from pathlib import Path
import hashlib,json,sys
source,out=map(Path,sys.argv[1:]);expected=json.loads((out/'source-hashes.json').read_text())
for rel,digest in expected.items():
    for base in (source,out/'source'):
        assert hashlib.sha256((base/rel).read_bytes()).hexdigest()==digest,str(base/rel)
(out/'source-stability.txt').write_text('All live and copied source hashes match the launch manifest.\n')
PY
date -u '+%Y-%m-%d %H:%M:%S UTC' > "$work_dir/finished.txt"
printf 'PASS: closed arithmetic original typing iff literal55 and compact52 derivability; native encoding agreement is separate.\n'
