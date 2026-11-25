"""Read surviving evidence and sources; never compile or reconstruct old logs."""
from pathlib import Path
import collections
import datetime
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[3]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


frozen = read(BASE / "worker-validity/review/CURRENT-FREEZE-ADDENDUM.json")
prior = read(BASE / "worker-validity/prior-proofs.json")
final = {
    "theories/self_consistency/" + name + ".v": value
    for name, value in frozen["final_sources"].items()
}
for sources in (prior, final):
    for name, expected in sources.items():
        assert sha(ROOT / name) == expected, name

worker_checks = {}
reference_hashes = {}
for worker, name in (
    ("worker-validity", "manifest.json"),
    ("worker-assembly", "hashes.json"),
    ("worker-context-realization", "manifest.json"),
    ("worker-root", "hashes.json"),
):
    p = BASE / worker / name
    data = read(p)
    artifacts = data.get("artifacts", data)
    for rel, expected in artifacts.items():
        assert sha(p.parent / rel) == expected, str(p.parent / rel)
    worker_checks[worker] = len(artifacts)
    reference_hashes[str(p.relative_to(ROOT))] = sha(p)

archives = {name: [] for name in final}
for worker in worker_checks:
    for p in (BASE / worker).rglob("*"):
        if p.is_file() and (p.name.endswith(".v") or p.name.endswith(".v.snapshot")):
            name = "theories/self_consistency/" + p.name.split(".v")[0] + ".v"
            if name in final and sha(p) == final[name]:
                archives[name].append(str(p.relative_to(ROOT)))
assert all(archives.values()), "A final source lacks an exact durable source version"

baseline = BASE / "worker-root"
head = git("rev-parse", "HEAD")
index = hashlib.sha256(git("ls-files", "--stage", "-z")).hexdigest()
cached = hashlib.sha256(git("diff", "--cached", "--binary")).hexdigest()
assert head == (baseline / "head.before").read_bytes()
assert index == (baseline / "index.before.sha256").read_text().strip()
assert cached == (baseline / "cached.before.sha256").read_text().strip()

survivors = read(HERE / "survivors.json")
for name, data in survivors["files"].items():
    assert sha(HERE / "old-survivors" / name) == data["sha256"]
lines = (HERE / "old-survivors/fresh.log").read_text().splitlines()
reports = {}
current = None
for line in lines:
    if line.startswith("AUDIT-BEGIN "):
        assert current is None
        current = line[len("AUDIT-BEGIN "):]
        assert current not in reports
        contents = []
    elif line.startswith("AUDIT-END "):
        assert current == line[len("AUDIT-END "):]
        assert contents.count("Closed under the global context") == 1, current
        reports[current] = "Closed under the global context"
        current = None
    elif current is not None:
        contents.append(line)
assert current is None and len(reports) == 424
assert (HERE / "old-survivors/fresh.exit").read_text().strip() == "0"
assert (HERE / "old-survivors/fresh.end").read_text().strip() == "2026-10-30T23:19:09Z"

for rel in (
    "worker-validity/prior-proofs.json",
    "worker-validity/review/CURRENT-FREEZE-ADDENDUM.json",
    "worker-validity/review/CURRENT-FREEZE-ADDENDUM.md",
    "worker-validity/review/script-review/review-validation.json",
    "worker-validity/tool-version.json",
    "COMMANDS.md",
):
    reference_hashes[str((BASE / rel).relative_to(ROOT))] = sha(BASE / rel)

result = {
    "verified_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "scope": "Recovery verification only; no proof build or kernel check run",
    "full_acceptance_established": False,
    "old_fresh_build": {
        "start": "2026-10-30T19:03:06Z",
        "start_provenance": "Observed fresh.start before subsequent temporary-file loss; also reported by root",
        "end": "2026-10-30T23:19:09Z",
        "exit": 0,
        "elapsed_timestamp_seconds": 15363,
        "timing_limit": "Elapsed timestamp interval only; compiler CPU, suspension and scheduling breakdown unknown",
        "post_retrieval_observed_at": "2026-11-04T22:56:19.456692+00:00",
        "retrieval_provenance": "Parent reports write_stdin retrieved session49741 exit0, followed by this timestamped observation; exact retrieval instant unavailable",
        "post_completion_to_observation_seconds": 430630.456692,
        "log_lines": len(lines),
        "marked_reports": len(reports),
        "all_marked_reports_closed": True,
        "reports_by_module": dict(sorted(collections.Counter(n.split('.')[2] for n in reports).items())),
        "recursive_kernel": "Never launched according to parent; no recursive-kernel log or result survives",
    },
    "prior_source_count": len(prior),
    "prior_sources_unchanged": True,
    "final_source_count": len(final),
    "final_sources_unchanged": True,
    "final_sources": final,
    "exact_durable_final_source_versions": archives,
    "worker_artifacts_verified": worker_checks,
    "worker_artifact_count": sum(worker_checks.values()),
    "head": head.decode().strip(),
    "index_sha256": index,
    "staged_diff_sha256": cached,
    "head_index_staged_unchanged": True,
    "reference_hashes": reference_hashes,
    "old_surviving_file_count_at_capture": len(survivors["files"]),
    "recommendation": "New complete source-only fresh build, recursive VM kernel check, fresh pristine inventory comparison, coverage and preservation audit; keep old build evidence separately labelled",
}
dump(HERE / "result.json", result)
dump(HERE / "declaration-reports.json", reports)
dump(HERE / "hashes.json", {
    str(p.relative_to(HERE)): sha(p)
    for p in sorted(HERE.rglob("*"))
    if p.is_file() and p.name != "hashes.json"
})
print(json.dumps({k: result[k] for k in (
    "verified_at", "prior_source_count", "final_source_count",
    "worker_artifact_count", "head_index_staged_unchanged",
    "full_acceptance_established",
)}, indent=2))
