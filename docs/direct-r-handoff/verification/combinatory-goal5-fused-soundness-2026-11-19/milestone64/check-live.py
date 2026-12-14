from pathlib import Path
import hashlib, json

archive = Path(__file__).resolve().parent
repo = next(p for p in archive.parents if (p / "dune-project").is_file())
checks = [archive.parent / ("milestone" + str(i)) for i in range(60, 65)]
sources, roots, declarations, revised = {}, set(), set(), []
for check in checks:
    result = json.loads((check / "results.json").read_text())
    assert result["recursive_context_identical"], check
    current = json.loads((check / "source-map.json").read_text())
    for path, digest in current.items():
        if path in sources and sources[path] != digest:
            revised.append({"path": path, "superseded_hash": sources[path],
                            "accepted_hash": digest, "replacement_run": check.name})
        sources[path] = digest
    roots.update(json.loads((check / "roots.json").read_text()))
    declarations.update(json.loads((check / "audit-declarations.json").read_text()))
expected = "theories/self_consistency/ArithmeticFusedRankOneReplaceBound.v"
assert [(r["path"], r["replacement_run"]) for r in revised] == [(expected, "milestone64")], revised
for path, digest in sources.items():
    assert hashlib.sha256((repo / path).read_bytes()).hexdigest() == digest, path
report = {"scope": "Combined source inventory across accepted runs; only milestone64 is the fresh recursive check for this turn.", "runs": [p.name for p in checks], "canonical_sources": len(sources),
          "distinct_roots": len(roots), "distinct_closed_named_reports": len(declarations),
          "superseded_source_versions": revised, "all_live_hashes_match": True,
          "all_recursive_contexts_match_pristine": True}
(archive / "live-check.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
