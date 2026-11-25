#!/usr/bin/env python3
"""Fresh recursive kernel and theorem-assumption checks for a committed Step 2 handover."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

BASELINE = "723cf2ec61c737ae82ba33d2e7db44f650122b0e"
MANIFEST = Path("docs/direct-r-handoff/STEP2-AUDIT-ROOTS.txt")
LIBRARY = Path("theories/self_consistency")
AUDIT = "PortableStep2Audit"
IDENTIFIER = r"[A-Za-z_][A-Za-z0-9_']*"
PINNED = {
    "dune": "3.23.1",
    "ocaml-base-compiler": "4.14.2",
    "rocq-core": "9.2.0",
    "rocq-stdlib": "9.1.0",
    "rocq-equations": "1.3.2+9.2",
}


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


class Checks:
    def __init__(self, directory, environment):
        self.directory = directory
        self.environment = environment

    def run(self, name, command, cwd):
        """Every stage retains its command, exit, timing and raw merged output."""
        log = self.directory / (name + ".log")
        receipt = self.directory / (name + ".json")
        command = list(map(str, command))
        start = time.monotonic()
        data = dict(argv=command, cwd=str(cwd), start=now())
        write_json(receipt, data)
        print(name, flush=True)
        with log.open("wb") as output:
            try:
                result = subprocess.run(command, cwd=cwd, env=self.environment,
                                        stdin=subprocess.DEVNULL, stdout=output,
                                        stderr=subprocess.STDOUT, check=False)
                status = result.returncode
            except OSError as error:
                output.write((str(error) + "\n").encode())
                status = 127
        data.update(exit=status, end=now(), seconds=time.monotonic() - start,
                    log_sha256=digest(log))
        write_json(receipt, data)
        if status:
            raise RuntimeError(f"{name} exited {status}; see {log}")
        return log


def snapshot(checks, repo, revision, name, required, optional=()):
    resolved = checks.run(name + "-revision",
                          ["git", "rev-parse", "--verify", "--end-of-options", revision + "^{commit}"], repo)
    commit = resolved.read_text().strip()
    listing = checks.run(name + "-tree", ["git", "ls-tree", "--name-only", commit], repo)
    paths = list(map(str, required)) + [p for p in optional if p in listing.read_text().splitlines()]
    archive = checks.directory / (name + ".tar")
    checks.run(name + "-archive", ["git", "archive", "--format=tar", "-o", archive, commit, "--", *paths], repo)
    location = checks.directory / (name + "-sources")
    location.mkdir()
    checks.run(name + "-extract", ["tar", "-xf", archive, "-C", location], repo)
    return commit, location


def endpoints(source):
    lines = (source / MANIFEST).read_text().splitlines()
    requested = []
    for index, line in enumerate(lines, 1):
        entry = line.split("#", 1)[0].strip()
        if not entry:
            continue
        if not re.fullmatch(rf"{IDENTIFIER}(?:\.{IDENTIFIER})*", entry):
            raise ValueError(f"invalid audit selector at line {index}: {entry}")
        module = entry.split(".")[0]
        contents = (source / LIBRARY / (module + ".v")).read_text()
        if "." in entry:
            selected = [entry]
        else:
            # Module selectors use the same public declarations printed by the committed source.
            selected = re.findall(rf"(?m)^\s*Print\s+Assumptions\s+({module}(?:\.{IDENTIFIER})+)\s*\.", contents)
        if not selected:
            raise ValueError(f"{entry} names no public assumption reports")
        for theorem in selected:
            if theorem in requested:
                raise ValueError(f"duplicate audit declaration {theorem}")
            requested.append(theorem)
    if not requested:
        raise ValueError(f"{MANIFEST} contains no declarations")
    return requested


def audit(source, requested):
    modules = sorted({name.split(".")[0] for name in requested})
    directory = source / LIBRARY
    audit_path = directory / (AUDIT + ".v")
    if audit_path.exists():
        raise ValueError(f"generated audit would shadow {audit_path}")
    document = ["From PTSrk.SelfConsistency Require Import " + " ".join(modules) + "."]
    for name in requested:
        document.extend([f'Goal True. idtac "BEGIN {name}". Abort.', f"Print Assumptions {name}.",
                         f'Goal True. idtac "END {name}". Abort.'])
    audit_path.write_text("\n".join(document) + "\n")
    dune = directory / "dune"
    previous = digest(dune)
    text = dune.read_text()
    updated, count = re.subn(r"(?m)^(\s*\(modules\s+)", rf"\g<1>{AUDIT} ", text, count=1)
    if count != 1 or "(name PTSrk.SelfConsistency)" not in text:
        raise ValueError("cannot identify the canonical SelfConsistency Dune module registration")
    dune.write_text(updated)
    return dict(audit_sha256=digest(audit_path), canonical_dune_sha256=previous,
                audit_dune_sha256=digest(dune), roots=modules, declarations=requested)


def coverage(log, expected):
    reported, active, content = [], None, []
    with log.open(encoding="utf-8", errors="replace") as source:
        for raw in source:
            line = raw.strip()
            if line.startswith("BEGIN "):
                if active:
                    raise ValueError(f"incomplete assumption report for {active}")
                active, content = line[6:], []
            elif line.startswith("END "):
                if active != line[4:] or content != ["Closed under the global context"]:
                    raise ValueError(f"unexpected assumption report for {line[4:]}: {content}")
                reported.append(active)
                active = None
            elif active and line:
                content.append(line)
    if active or reported != expected:
        raise ValueError("audit markers do not cover each selected declaration exactly once in order")
    return reported


def kernel(checks, name, src, built, theory, required):
    base = built / "default" / "theories"
    mappings = [("PTSrk", base)]
    if name == "current":
        mappings.extend([("Interpretation_of_R", base / "Interpretation_of_R"),
                         ("PTSrk.NormalizationComplexity", base / "NormalizationComplexity"),
                         ("PTSrk.SelfConsistency", base / "self_consistency")])
    args = ["opam", "exec", "--", "rocq", "check", "-o", "-bytecode-compiler", "yes"]
    for logical, directory in mappings:
        args.extend(["-Q", directory, logical])
    log = checks.run(name + "-kernel", args + [theory], src)
    seen, summary = set(), bytearray()
    with log.open("rb") as source:
        for line in source:
            if line.startswith(b"Checking library: "):
                seen.add(line[len(b"Checking library: "):].strip().decode())
            if summary or line.strip() == b"CONTEXT SUMMARY":
                summary.extend(line)
    if not summary or not set(required).issubset(seen):
        raise ValueError(f"{name} kernel omitted context summary or {sorted(set(required) - seen)}")
    for item in sorted(seen):
        for logical, directory in reversed(mappings):
            if item.startswith(logical + "."):
                obj = directory.joinpath(*item[len(logical) + 1:].split(".")).with_suffix(".vo")
                if not obj.is_file():
                    raise ValueError(f"{name} used project library outside the fresh build: {item}")
                break
    (checks.directory / (name + "-footer.txt")).write_bytes(summary)
    return bytes(summary), len(seen)


def source_map(src, build):
    compiled = build / "default"
    result = {}
    for obj in compiled.rglob("*.vo"):
        path = obj.relative_to(compiled).with_suffix(".v")
        source = src / path
        if not source.is_file() or digest(source) != digest(compiled / path):
            raise ValueError(f"compiled source disagrees with snapshot: {path}")
        result[str(path)] = {"source_sha256": digest(source), "object_sha256": digest(obj)}
    if not result:
        raise ValueError("Dune produced no Rocq objects")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD", help="commit or local Git ref to audit")
    parser.add_argument("--output", "--work-dir", type=Path, help="new, private directory for snapshots, builds and evidence")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("DIRECT_R_JOBS", "4")))
    parser.add_argument("--prepare-only", action="store_true", help="prepare committed sources and audit without claiming verification")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    if options.output:
        work = options.output.expanduser().resolve()
        if work.exists():
            parser.error("--output must be a new directory")
        work.mkdir(mode=0o700, parents=True)
    else:
        work = Path(tempfile.mkdtemp(prefix="pts-rk-step2-")).resolve()
    print(f"Evidence directory: {work}", flush=True)
    root = Path(__file__).resolve().parent.parent
    env = os.environ.copy()
    pinned = Path(env.get("DIRECT_R_LOCAL_HOME", Path(env.get("XDG_DATA_HOME", Path.home() / ".local/share")) / "pts-rk-ci"))
    if (pinned / "bin/opam").exists():
        env["PATH"] = str(pinned / "bin") + os.pathsep + env.get("PATH", "")
        env["OPAMROOT"] = str(pinned / "opam")
        env["OPAMSWITCH"] = env.get("DIRECT_R_LOCAL_SWITCH", "pts-rk-ci")
    checks = Checks(work, env)
    write_json(work / "result.json", {"status": "started", "driver_sha256": digest(Path(__file__))})
    try:
        _, baseline = snapshot(checks, root, BASELINE, "pristine", ["dune-project", "theories"])
        commit, current = snapshot(checks, root, options.revision, "current", ["dune-project", "theories", MANIFEST], ["dune", "vendor"])
        requested = endpoints(current)
        inputs = audit(current, requested)
        inputs.update(current_revision=commit, pristine_revision=BASELINE, driver_sha256=digest(Path(__file__)),
                      manifest_sha256=digest(current / MANIFEST))
        write_json(work / "inputs.json", inputs)
        if options.prepare_only:
            write_json(work / "result.json", {"status": "prepared", "current_revision": commit})
            return
        versions = checks.run("versions", ["opam", "list", "--installed", "--color=never",
                              "--columns=name,version", "--short", *PINNED], root).read_text()
        installed = dict(line.split() for line in versions.splitlines() if line.split() and line.split()[0] in PINNED)
        if installed != PINNED:
            raise ValueError(f"toolchain differs from pinned package set: {installed}")
        checks.run("rocq-version", ["opam", "exec", "--", "rocq", "--version"], root)
        footers, counts = {}, {}
        for name, src, obj, logical, required in [
            ("pristine", baseline, "theories/Ranks.vo", "PTSrk.Ranks", ["PTSrk.Ranks"]),
            ("current", current, str(LIBRARY / (AUDIT + ".vo")), "PTSrk.SelfConsistency." + AUDIT,
             ["PTSrk.SelfConsistency." + m for m in inputs["roots"] + [AUDIT]])]:
            build = work / (name + "-build")
            log = checks.run(name + "-build", ["opam", "exec", "--", "dune", "build", "--root", src,
                             "--build-dir", build, "--cache=disabled", "--display=short", "--no-buffer",
                             "-j", options.jobs, obj], src)
            if name == "current":
                write_json(work / "closed-reports.json", coverage(log, requested))
            hashes = source_map(src, build)
            write_json(work / (name + "-source-map.json"), hashes)
            footers[name], checked = kernel(checks, name, src, build, logical, required)
            counts[name] = {"built": len(hashes), "recursively_checked": checked}
        if footers["current"] != footers["pristine"]:
            raise ValueError("the complete recursive assumption context differs from pristine Ranks")
        write_json(work / "result.json", {"status": "passed", "revision": commit,
                   "closed_reports": len(requested), "recursive_footer_identical": True, "counts": counts})
        print(f"Passed {len(requested)} closed reports; recursive context equals pristine Ranks.")
    except Exception as error:
        write_json(work / "result.json", {"status": "failed", "error": str(error)})
        raise


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
