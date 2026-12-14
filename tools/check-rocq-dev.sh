#!/usr/bin/env bash
# Incremental feedback only. Final acceptance still needs the fresh audit.
set -euo pipefail

usage() {
  printf '%s\n' 'Usage: bash tools/check-rocq-dev.sh theories/path/Module.vo [TARGET ...]' \
    'Targets may also be @theories/path/audit aliases.' \
    'Uses the pinned toolchain and a reusable Dune build directory.' \
    'Cached success is NOT a fresh assumption/kernel audit.'
}
if [[ ${1:-} == --help ]]; then usage; exit 0; fi
if (( $# == 0 )); then usage >&2; exit 2; fi
for target in "$@"; do
  case "/$target/" in
    */../*|*/./*) printf 'Target must not contain . or .. components.\n' >&2; exit 2 ;;
  esac
  case "$target" in
    theories/*|@theories/*) ;;
    *) printf 'Expected a theories target, got: %s\n' "$target" >&2; exit 2 ;;
  esac
done

dev_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
dev_toolchain="${DIRECT_R_LOCAL_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/pts-rk-ci}"
export PATH="$dev_toolchain/bin:$PATH"
export OPAMROOT="$dev_toolchain/opam"
export OPAMSWITCH="${DIRECT_R_LOCAL_SWITCH:-pts-rk-ci}"
dev_build="${PTSRK_DEV_BUILD_DIR:-$dev_root/_build/rocq-dev}"
dev_logs="${PTSRK_DEV_LOG_DIR:-$dev_root/_build/rocq-dev-logs}"
dev_jobs="${DIRECT_R_JOBS:-2}"
dev_timeout="${DIRECT_R_STAGE_SECONDS:-1200}"
for dev_value in "$dev_jobs" "$dev_timeout"; do
  if [[ ! "$dev_value" =~ ^[1-9][0-9]*$ ]]; then
    printf 'Jobs and timeout must be positive integers.\n' >&2; exit 2
  fi
done
case "$dev_build" in /*) ;; *) printf 'PTSRK_DEV_BUILD_DIR must be absolute.\n' >&2; exit 2 ;; esac
case "$dev_build/" in
  */../*|*/./*) printf 'Build directory must not contain . or .. components.\n' >&2; exit 2 ;;
esac
if [[ -d "$dev_build" ]]; then dev_build="$(cd "$dev_build" && pwd -P)"; fi
if [[ "$dev_build" == / || "$dev_root/" == "$dev_build/"* ]]; then
  printf 'Build directory must not be the workspace or one of its ancestors.\n' >&2
  exit 2
fi
for dev_tool in opam timeout; do
  command -v "$dev_tool" >/dev/null || { printf 'Missing tool: %s\n' "$dev_tool" >&2; exit 127; }
done
cd "$dev_root"
# Resolve macOS /tmp -> /private/tmp consistently on the FIRST run too;
# otherwise Dune sees different build roots and recompiles the second run.
mkdir -p "$dev_build"
dev_build="$(cd "$dev_build" && pwd -P)"
mkdir -p "$dev_logs"
dev_run="$(mktemp -d "$dev_logs/run.XXXXXX")"
dev_command=(opam exec -- timeout "$dev_timeout" dune build --root "$dev_root"
  --build-dir "$dev_build" --display=short --no-buffer -j "$dev_jobs" "$@")
printf '%q ' "${dev_command[@]}" > "$dev_run/command.txt"
printf '\n' >> "$dev_run/command.txt"
date -u '+%Y-%m-%dT%H:%M:%SZ' > "$dev_run/start.txt"
printf 'Incremental feedback (not fresh acceptance). Logs: %s\n' "$dev_run"
dev_started=$SECONDS
set +e
"${dev_command[@]}" 2>&1 | tee "$dev_run/build.log"
dev_exit=$?
set -e
printf '%s\n' "$dev_exit" > "$dev_run/exit.txt"
date -u '+%Y-%m-%dT%H:%M:%SZ' > "$dev_run/end.txt"
printf '%s\n' "$((SECONDS - dev_started))" > "$dev_run/elapsed-seconds.txt"
printf 'Incremental check: exit %s, %ss. No fresh-assumption claim.\n' \
  "$dev_exit" "$((SECONDS - dev_started))"
exit "$dev_exit"
