#!/usr/bin/env bash
# Incremental safe feedback, not fresh acceptance. Never imports user interfaces.
set -euo pipefail
usage() {
  printf '%s\n' 'Usage: bash tools/check-agda-dev.sh Module.agda' \
    'Existing basename in theories/CombinatoryLogic-rk/agda; not fresh acceptance.' \
    'Set AGDA_BIN and CUBICAL_DIR. PTSRK_AGDA_DEV_DIR selects a reusable cache.' \
    'PTSRK_AGDA_SECONDS defaults to 180; PTSRK_AGDA_HEARTBEAT defaults to 20 (max 30).'
}
fail() { printf '%s\n' "$*" >&2; exit 2; }
if [[ ${1:-} == --help ]]; then usage; exit 0; fi
[[ $# == 1 && $1 =~ ^[A-Za-z][A-Za-z0-9_]*\.agda$ ]] || { usage >&2; exit 2; }
dev_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)
dev_sources="$dev_root/theories/CombinatoryLogic-rk/agda"
[[ -f "$dev_sources/$1" ]] || fail "No source: $1"
dev_seconds=${PTSRK_AGDA_SECONDS:-180}
dev_heartbeat=${PTSRK_AGDA_HEARTBEAT:-20}
[[ $dev_seconds =~ ^[1-9][0-9]*$ ]] || fail 'Timeout must be a positive integer.'
[[ $dev_heartbeat =~ ^[1-9][0-9]*$ && $dev_heartbeat -le 30 ]] || fail 'Heartbeat must be 1..30 seconds.'
dev_base=${PTSRK_AGDA_DEV_DIR:-$dev_root/_build/agda-dev}
case "$dev_base/" in /*/../*|/*/./*|//|/) fail 'Unsafe cache path.' ;; /*/) ;; *) fail 'Cache must be absolute.' ;; esac
mkdir -p "$dev_base"
dev_base=$(cd "$dev_base" && pwd -P)
[[ $dev_root/ != "$dev_base/"* && $dev_base != "$dev_sources" ]] || fail 'Cache cannot be the workspace, its ancestor or the source directory.'
command -v python3 >/dev/null || fail 'python3 is required for monotonic process supervision.'
dev_compiler=$(command -v "${AGDA_BIN:-agda}") || fail 'Agda executable not found.'
dev_compiler=$(cd "$(dirname "$dev_compiler")" && printf '%s/%s' "$(pwd -P)" "$(basename "$dev_compiler")")
dev_version=$("$dev_compiler" --version)
[[ $dev_version == 'Agda version 2.8.0-3d04bac'* ]] || fail "Unpinned compiler: $dev_version"
: "${CUBICAL_DIR:?Set CUBICAL_DIR to the pinned Cubical v0.9 checkout}"
dev_cubical=$(cd "$CUBICAL_DIR" && pwd -P)
dev_revision=b150186d2544e7efeddd31e5d14a8b9ecbb100f7
[[ $(git -C "$dev_cubical" rev-parse HEAD) == "$dev_revision" ]] || fail 'Unpinned Cubical revision.'
git -C "$dev_cubical" diff --exit-code HEAD -- '*.agda' '*.agda-lib'
[[ -z $(git -C "$dev_cubical" ls-files --others --exclude-standard -- '*.agda' '*.agda-lib') ]] || fail 'Untracked Cubical sources.'
dev_key=$(shasum -a 256 "$dev_compiler" | cut -d ' ' -f 1)
dev_cache="$dev_base/$dev_key-$dev_revision"
mkdir -p "$dev_cache"
mkdir "$dev_cache/lock" 2>/dev/null || fail "Cache busy: $dev_cache/lock (remove only after verifying no owner is alive)."
trap 'rmdir "$dev_cache/lock"' EXIT
dev_supervisor=
interrupt() {
  local signal=$1 code=$2
  trap '' INT TERM
  if [[ -n "$dev_supervisor" ]]; then
    kill -"$signal" "$dev_supervisor" 2>/dev/null || true
    wait "$dev_supervisor" || true
  fi
  exit "$code"
}
trap 'interrupt INT 130' INT
trap 'interrupt TERM 143' TERM
printf '%s\n' "$$" > "$dev_cache/owner.txt"
mkdir -p "$dev_cache/source" "$dev_cache/config" "$dev_cache/data" "$dev_cache/objects" "$dev_cache/versions" "$dev_cache/runs"
if [[ ! -f "$dev_cache/cubical.ready" ]]; then
  mkdir -p "$dev_cache/cubical"
  git -C "$dev_cubical" archive "$dev_revision" | tar -x -C "$dev_cache/cubical"
  touch "$dev_cache/cubical.ready"
fi
dev_run=$(mktemp -d "$dev_cache/runs/run.XXXXXX")
printf '%s\n' "$dev_version" > "$dev_run/version.txt"
(cd "$dev_sources" && shasum -a 256 ./*.agda) > "$dev_cache/pending.sha256"
dev_source_key=$(shasum -a 256 "$dev_cache/pending.sha256" | cut -d ' ' -f 1)
dev_manifest="$dev_cache/versions/$dev_source_key.sha256"
if [[ ! -f "$dev_cache/versions/$dev_source_key.sha256" ]]; then
  while read -r digest name; do
    [[ -f "$dev_cache/objects/$digest.agda" ]] || cp "$dev_sources/${name#./}" "$dev_cache/objects/$digest.agda"
    [[ $(shasum -a 256 "$dev_cache/objects/$digest.agda" | cut -d ' ' -f 1) == "$digest" ]] || fail 'Source snapshot changed while copying.'
  done < "$dev_cache/pending.sha256"
  mv "$dev_cache/pending.sha256" "$dev_manifest"
fi
for dev_source in "$dev_sources"/*.agda; do
  dev_copy="$dev_cache/source/$(basename "$dev_source")"
  cmp -s "$dev_source" "$dev_copy" || cp "$dev_source" "$dev_copy"
done
for dev_copy in "$dev_cache/source"/*.agda; do
  [[ -f "$dev_sources/$(basename "$dev_copy")" ]] || rm -- "$dev_copy"
done
(cd "$dev_cache/source" && shasum -a 256 ./*.agda) | cmp - "$dev_manifest"
dev_helper_key=$(shasum -a 256 "${BASH_SOURCE[0]}" | cut -d ' ' -f 1)
[[ -f "$dev_cache/objects/$dev_helper_key.sh" ]] || cp "${BASH_SOURCE[0]}" "$dev_cache/objects/$dev_helper_key.sh"
printf 'source=%s\nhelper=%s\n' "$dev_source_key" "$dev_helper_key" > "$dev_run/snapshot.txt"
export AGDA_DIR="$dev_cache/config" XDG_DATA_HOME="$dev_cache/data"
dev_command=("$dev_compiler" +RTS -M3G -RTS --safe --no-default-libraries
  -i "$dev_cache/cubical" -i "$dev_cache/source" "$dev_cache/source/$1")
printf 'AGDA_DIR=%q XDG_DATA_HOME=%q ' "$AGDA_DIR" "$XDG_DATA_HOME" > "$dev_run/command.txt"
printf '%q ' "${dev_command[@]}" >> "$dev_run/command.txt"
printf '\n' >> "$dev_run/command.txt"
printf 'Incremental feedback, NOT fresh acceptance. Logs: %s\n' "$dev_run"
set +e
python3 - "$dev_run" "$dev_seconds" "$dev_heartbeat" "${dev_command[@]}" <<'PY' &
import datetime, os, pathlib, signal, subprocess, sys, time
run = pathlib.Path(sys.argv[1])
limit, heartbeat = map(int, sys.argv[2:4])
def stamp(name, value):
    (run / name).write_text(str(value) + '\n')
def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
started = time.monotonic()
stamp('launch-utc.txt', utc())
stamp('timeout-seconds.txt', limit)
with (run / 'check.log').open('wb') as log:
    process = subprocess.Popen(sys.argv[4:], stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
    def interrupt(signum, frame):
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
        stamp('exit-code.txt', 128 + signum)
        stamp('completion-utc.txt', utc())
        stamp('elapsed-seconds.txt', f'{time.monotonic() - started:.3f}')
        raise SystemExit(128 + signum)
    signal.signal(signal.SIGINT, interrupt)
    signal.signal(signal.SIGTERM, interrupt)
    position, next_beat, status = 0, started + heartbeat, None
    while status is None:
        status = process.poll()
        now = time.monotonic()
        if status is None and now - started >= limit:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            status = 124
        with (run / 'check.log').open('rb') as output:
            output.seek(position)
            chunk = output.read()
            position = output.tell()
        if chunk:
            sys.stdout.buffer.write(chunk)
            sys.stdout.flush()
        if status is None and now >= next_beat:
            print(f'[Agda running: {now - started:.1f}s / {limit}s]', flush=True)
            next_beat = now + heartbeat
        if status is None:
            time.sleep(0.2)
status = status if status >= 0 else 128 - status
stamp('completion-utc.txt', utc())
stamp('elapsed-seconds.txt', f'{time.monotonic() - started:.3f}')
stamp('exit-code.txt', status)
print(f'Compiler exit {status}; elapsed {time.monotonic() - started:.3f}s. Not fresh acceptance.')
sys.exit(status)
PY
dev_supervisor=$!
wait "$dev_supervisor"
dev_exit=$?
set -e
if ! (cd "$dev_sources" && shasum -a 256 ./*.agda) | cmp - "$dev_manifest"; then
  printf 'Sources changed during checking; result is not current.\n' >&2
  [[ $dev_exit != 0 ]] || dev_exit=2
fi
printf '%s\n' "$dev_exit" > "$dev_run/helper-exit-code.txt"
exit "$dev_exit"
