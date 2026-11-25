#!/usr/bin/env bash
# Isolated fixtures plus a real PTSPrelude cold/warm check; no proof edits.
set -euo pipefail
test_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)
test_scratch=$(mktemp -d /tmp/pts-rk-agda-dev-test.XXXXXX)
test_fixture="$test_scratch/fixture"
mkdir -p "$test_fixture/tools" "$test_fixture/theories/CombinatoryLogic-rk/agda"
cp "$test_root/tools/check-agda-dev.sh" "$test_fixture/tools/"
test_source="$test_fixture/theories/CombinatoryLogic-rk/agda/Fixture.agda"
printf 'module Fixture where\n' > "$test_source"
export PTSRK_AGDA_DEV_DIR="$test_scratch/cache"
test_helper="$test_fixture/tools/check-agda-dev.sh"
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
  [[ $actual == "$expected" ]] || { tail -30 "$test_scratch/$label.log"; printf 'FAIL %s: expected %s, got %s\n' "$label" "$expected" "$actual"; exit 1; }
  printf 'PASS %s (exit %s)\n' "$label" "$actual"
}
expect_exit 0 syntax bash -n "$test_helper"
expect_exit 0 help bash "$test_helper" --help
expect_exit 2 no-target bash "$test_helper"
expect_exit 2 traversal bash "$test_helper" ../Fixture.agda
expect_exit 2 absent bash "$test_helper" Missing.agda
expect_exit 2 timeout-value env PTSRK_AGDA_SECONDS=0 bash "$test_helper" Fixture.agda
expect_exit 2 heartbeat-value env PTSRK_AGDA_HEARTBEAT=31 bash "$test_helper" Fixture.agda
expect_exit 2 unsafe-cache env PTSRK_AGDA_DEV_DIR=/ bash "$test_helper" Fixture.agda
expect_exit 2 workspace-cache env PTSRK_AGDA_DEV_DIR="$test_fixture" bash "$test_helper" Fixture.agda
expect_exit 0 fixture-cold bash "$test_helper" Fixture.agda
test_run=$(sed -n 's/^Incremental feedback, NOT fresh acceptance. Logs: //p' "$test_scratch/fixture-cold.log")
test_cache=$(dirname "$(dirname "$test_run")")
expect_exit 0 fixture-warm bash "$test_helper" Fixture.agda
if rg -q 'Checking Fixture' "$test_scratch/fixture-warm.log"; then
  printf 'FAIL unchanged fixture was checked again\n'; exit 1
fi
[[ $(find "$test_cache/versions" -name '*.sha256' | wc -l) -eq 1 ]]
mkdir "$test_cache/lock"
expect_exit 2 concurrent-cache bash "$test_helper" Fixture.agda
rmdir "$test_cache/lock"
printf 'module Fixture where\nvalue : Set₁\nvalue = Set\n' > "$test_source"
expect_exit 0 changed-source bash "$test_helper" Fixture.agda
rg -q 'Checking Fixture' "$test_scratch/changed-source.log"
[[ $(find "$test_cache/versions" -name '*.sha256' | wc -l) -eq 2 ]]
[[ $(find "$test_cache/objects" -name '*.agda' | wc -l) -eq 2 ]]
printf 'module Fixture where\nvalue : Set\nvalue = unknown\n' > "$test_source"
expect_exit 42 invalid-source bash "$test_helper" Fixture.agda
printf 'module Fixture where\nvalue : Set₁\nvalue = Set\n' > "$test_source"
expect_exit 0 recovered-source bash "$test_helper" Fixture.agda
# A controlled sleeping wrapper tests timeout/heartbeat without a slow proof.
export TEST_REAL_AGDA=$(command -v "${AGDA_BIN:-agda}")
printf '%s\n' '#!/usr/bin/env bash' \
  'if [[ ${1:-} == --version ]]; then exec "$TEST_REAL_AGDA" --version; fi' \
  '[[ -z ${TEST_CHILD_PID:-} ]] || printf "%s\n" "$$" > "$TEST_CHILD_PID"' \
  'exec sleep 10' > "$test_scratch/sleep-agda"
chmod +x "$test_scratch/sleep-agda"
expect_exit 124 compiler-timeout env AGDA_BIN="$test_scratch/sleep-agda" PTSRK_AGDA_SECONDS=2 PTSRK_AGDA_HEARTBEAT=1 bash "$test_helper" Fixture.agda
rg -q 'Agda running:' "$test_scratch/compiler-timeout.log"
test_timeout_run=$(sed -n 's/^Incremental feedback, NOT fresh acceptance. Logs: //p' "$test_scratch/compiler-timeout.log")
[[ $(< "$test_timeout_run/exit-code.txt") == 124 ]]
[[ -s "$test_timeout_run/completion-utc.txt" && -s "$test_timeout_run/elapsed-seconds.txt" ]]
env AGDA_BIN="$test_scratch/sleep-agda" TEST_CHILD_PID="$test_scratch/child.pid" \
  bash "$test_helper" Fixture.agda > "$test_scratch/interrupted.log" 2>&1 &
test_parent=$!
for ((attempt=0; attempt<100; attempt++)); do
  [[ -s "$test_scratch/child.pid" ]] && break
  sleep 0.1
done
[[ -s "$test_scratch/child.pid" ]] || { kill -TERM "$test_parent"; wait "$test_parent" || true; exit 1; }
kill -TERM "$test_parent"
set +e
wait "$test_parent"
test_interrupted=$?
set -e
[[ $test_interrupted == 143 ]]
if kill -0 "$(< "$test_scratch/child.pid")" 2>/dev/null; then
  printf 'FAIL interrupted compiler survived\n'; exit 1
fi
test_interrupt_run=$(sed -n 's/^Incremental feedback, NOT fresh acceptance. Logs: //p' "$test_scratch/interrupted.log")
[[ $(< "$test_interrupt_run/exit-code.txt") == 143 ]]
[[ ! -d "$(dirname "$(dirname "$test_interrupt_run")")/lock" ]]
printf '%s\n' "$test_interrupted" > "$test_scratch/interrupted.exit"
printf 'PASS interrupted shell forwards signal, waits, then releases cache lock\n'
export PTSRK_AGDA_DEV_DIR="$test_scratch/real-cache"
expect_exit 0 real-cold bash "$test_root/tools/check-agda-dev.sh" PTSPrelude.agda
expect_exit 0 real-warm bash "$test_root/tools/check-agda-dev.sh" PTSPrelude.agda
if rg -q 'Checking PTSPrelude' "$test_scratch/real-warm.log"; then
  printf 'FAIL unchanged real module was checked again\n'; exit 1
fi
printf 'PASS incremental Agda helper; evidence: %s\n' "$test_scratch"
