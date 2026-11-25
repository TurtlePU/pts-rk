"""Check the received proof sources and saved recursive evidence without compiling."""
import gzip
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "dune-project").is_file())


def load(name):
    return json.loads((HERE / name).read_bytes())


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.sha256(stream.read()).hexdigest()


def library(path):
    parts = Path(path).with_suffix("").parts
    check(parts[0] == "theories", path)
    prefixes = {"self_consistency": "PTSrk.SelfConsistency",
                "Interpretation_of_R": "Interpretation_of_R",
                "NormalizationComplexity": "PTSrk.NormalizationComplexity",
                "CombinatoryLogic-rk": "PTSrk.Combinatory"}
    if parts[1] in prefixes:
        return ".".join([prefixes[parts[1]], *parts[2:]])
    return ".".join(["PTSrk", *parts[1:]])


def main():
    result, inputs = load("result.json"), load("inputs.json")
    check(result["status"] == "passed" and result["revision"] == inputs["current_revision"], "audit result")
    subprocess.run(["git", "merge-base", "--is-ancestor", result["revision"], "HEAD"], cwd=ROOT, check=True)
    driver = ROOT / "tools/check-step2-handoff.py"
    check(digest(driver) == inputs["driver_sha256"], "verification driver")
    api = runpy.run_path(str(driver))
    check(digest(ROOT / api["MANIFEST"]) == inputs["manifest_sha256"], "public declaration manifest")
    check(digest(ROOT / api["LIBRARY"] / "dune") == inputs["canonical_dune_sha256"], "canonical Dune theory")
    declarations = api["endpoints"](ROOT)
    check(declarations == inputs["declarations"] == load("closed-reports.json"), "named closed reports")
    with gzip.open(HERE / "current-source-map.json.gz", "rt") as source:
        sources = json.load(source)
    generated = str(api["LIBRARY"] / (api["AUDIT"] + ".v"))
    check(sources[generated]["source_sha256"] == inputs["audit_sha256"], "generated audit source")
    for path, evidence in sources.items():
        if path != generated:
            check(digest(ROOT / path) == evidence["source_sha256"], path)
    for stage, receipt in load("stages.json").items():
        log = HERE / (stage + ".log.gz")
        hashed = hashlib.sha256()
        if log.is_file():
            with gzip.open(log, "rb") as stream:
                for block in iter(lambda: stream.read(1 << 20), b""):
                    hashed.update(block)
        check(receipt["exit"] == 0 and hashed.hexdigest() == receipt["log_sha256"], stage)
    with tempfile.TemporaryDirectory() as temp:
        build_log = Path(temp) / "current-build.log"
        with gzip.open(HERE / "current-build.log.gz", "rb") as src, build_log.open("wb") as dest:
            shutil.copyfileobj(src, dest)
        api["coverage"](build_log, declarations)
    project = set()
    with gzip.open(HERE / "current-kernel.log.gz", "rt") as stream:
        for line in stream:
            name = line.removeprefix("Checking library: ").strip()
            if line.startswith("Checking library: ") and name.startswith(("PTSrk.", "Interpretation_of_R.")):
                project.add(name)
    check(project == {library(p) for p in sources}, "recursive project coverage")
    saved = (HERE / "pristine-footer.txt").read_bytes()
    check(saved == (HERE / "current-footer.txt").read_bytes(), "stored assumption contexts")
    for stage in ("pristine", "current"):
        with gzip.open(HERE / (stage + "-kernel.log.gz"), "rb") as stream:
            for line in stream:
                if line.strip() == b"CONTEXT SUMMARY":
                    check(line + stream.read() == saved, stage + " kernel footer")
                    break
            else:
                raise ValueError(stage + " missing kernel footer")
    print(f"{len(sources)-1} proof sources, {len(project)} project objects, "
          f"{len(declarations)} closed reports and pristine context verified for {result['revision']}.")


if __name__ == "__main__":
    main()
