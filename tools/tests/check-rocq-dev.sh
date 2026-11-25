#!/usr/bin/env bash
# Small real-tool smoke test; logs stay in scratch and no proof sources change.
set -euo pipefail
test_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$test_root"
test_scratch="$(mktemp -d /tmp/pts-rk-dev-check-test.XXXXXX)"
export PTSRK_DEV_BUILD_DIR="$test_scratch/build"
export PTSRK_DEV_LOG_DIR="$test_scratch/logs"
expect_exit() {
  local expected=$1 label=$2 actual
  shift 2
  printf '%q ' "$@" > "$test_scratch/$label.command"
  printf '\n' >> "$test_scratch/$label.command"
  set +e
  "$@" > "$test_scratch/$label.log" 2>&1
  actual=$?
  set -e
  printf '%s\n' "$actual" > "$test_scratch/$label.exit"
  if [[ "$actual" != "$expected" ]]; then
    printf 'FAIL %s: expected %s, got %s\n' "$label" "$expected" "$actual"
    tail -20 "$test_scratch/$label.log"
    exit 1
  fi
  printf 'PASS %s (exit %s)\n' "$label" "$actual"
}
expect_exit 0 syntax bash -n tools/check-rocq-dev.sh
expect_exit 0 help bash tools/check-rocq-dev.sh --help
expect_exit 2 no-target bash tools/check-rocq-dev.sh
expect_exit 2 traversal bash tools/check-rocq-dev.sh theories/../README.md
expect_exit 2 wrong-target bash tools/check-rocq-dev.sh README.md
expect_exit 2 zero-jobs env DIRECT_R_JOBS=0 bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 2 bad-timeout env DIRECT_R_STAGE_SECONDS=-1 bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 2 relative-build env PTSRK_DEV_BUILD_DIR=relative bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 2 root-build env PTSRK_DEV_BUILD_DIR=/ bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 2 workspace-build env PTSRK_DEV_BUILD_DIR="$test_root" bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 0 first-build bash tools/check-rocq-dev.sh theories/Syntax.vo
expect_exit 0 cached-build bash tools/check-rocq-dev.sh theories/Syntax.vo
if rg -q 'rocq theories/Syntax' "$test_scratch/cached-build.log"; then
  printf 'FAIL: unchanged Syntax was compiled again\n'; exit 1
fi
expect_exit 1 failing-build bash tools/check-rocq-dev.sh theories/DefinitelyMissingLatencyProbe.vo
printf 'PASS development helper; evidence: %s\n' "$test_scratch"
