"""Match verbatim listings and build the PDF destinations for their Rocq badges."""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import argparse
import hashlib
import json
import zipfile
import re

paper = Path(__file__).resolve().parent
repo = paper.parent
proof = repo / "theories/internal_consistency"
src = proof / "rocq"
sc = src / "PTSrk/SelfConsistency"
fr = src / "FiniteReflection"
hw = src / "Hw"
companion = proof / "pakhomov/rocq/Hw"
pins = json.loads((paper / "badge-sources.json").read_text())
sources = [
    sc/"NativeProofCodes.v", sc/"ExplicitBinaryProofs.v", sc/"ExplicitBinaryProofs.v",
    sc/"ExplicitBinaryProofs.v", sc/"ArithmeticCheckerArithmetization.v",
    fr/"Trace.v", fr/"Use.v", sc/"ArithmeticCutCheckerTrace.v",
    src/"ManuscriptStepTwo/Endpoint.v",
    companion/"EAHReverseTranslation.v", companion/"HConsistencyNativeComplete.v", fr/"Trace.v",
    src/"ProofSpecific/Direct.v",
    src/"RankFragmentTarget/Instance.v",
    fr/"Reading.v", fr/"Reading.v", fr/"Reading.v", fr/"Inference.v", fr/"Diagram.v",
    fr/"Diagram.v", fr/"Specialize.v", fr/"Trace.v", fr/"Witness.v", fr/"Witness.v", fr/"Witness.v",
    src/"Interpretation_of_R/functional/DirectRFirstOrder.v",
    src/"Interpretation_of_R/functional/DirectRFirstOrder.v",
    src/"Interpretation_of_R/functional/DirectRTheorem7.v", fr/"Use.v", fr/"Witness.v",
    fr/"Use.v", fr/"Use.v",
]

# Declarations referred to in the prose outside the verbatim extracts.
extra_sources = [
    proof/"kernel/Syntax.v", proof/"kernel/Ranks.v",
    sc/"ArithmeticDoubleTowerDomain.v", hw/"CertifiedForwardTranslation.v",
    src/"AppendixA/FiniteModel.v", src/"ModelData/Table.v",
    src/"Robinson/ModelDiagram.v",
]
declaration = re.compile(
    r"^(Definition|Fixpoint|Inductive|Instance|Lemma|Theorem|Example) (\w+)", re.M)
proof_kinds = {"Theorem", "Lemma", "Example"}


@dataclass(frozen=True)
class Entry:
    path: Path
    name: str
    kind: str
    first: int
    last: int

    @property
    def key(self):
        return f"{self.path.stem}.{self.name}"

    @property
    def badge(self):
        return "Proof" if self.kind in proof_kinds else "Def"


def locate(path, name):
    lines = path.read_text().splitlines()
    starts = [(i, m[1]) for i, line in enumerate(lines)
              if (m := declaration.match(line)) and m[2] == name]
    if len(starts) != 1:
        raise ValueError(f"Expected one declaration of {name} in {path}")
    first, kind = starts[0]
    for i in range(first, len(lines)):
        if i > first and declaration.match(lines[i]):
            break
        if kind in proof_kinds:
            ended = re.search(r"\b(?:Qed|Defined)\.\s*$", lines[i])
        else:
            ended = lines[i].rstrip().endswith(".")
        if ended:
            return Entry(path, name, kind, first + 1, i + 1)
    raise ValueError(f"Missing end of {path}:{name}")


def collect():
    article = (paper/"Internal-consistency.tex").read_text()
    blocks = re.findall(r"^```coq\n(.*?)\n```$", article, re.M | re.S)
    if len(blocks) != len(sources):
        raise ValueError(f"Found {len(blocks)} extracts for {len(sources)} sources")
    entries, marks, expected = {}, [], Counter()
    for listing, (block, path) in enumerate(zip(blocks, sources), 1):
        content = path.read_text()
        if content.count(block + "\n") != 1:
            raise ValueError(f"Cannot identify verbatim extract in {path}: {block.splitlines()[0]}")
        declarations = list(declaration.finditer(block))
        if not declarations:
            raise ValueError(f"No badge target for extract {listing}")
        for match in declarations:
            entry = locate(path, match[2])
            line = block.count("\n", 0, match.start()) + 1
            if content.count("\n", 0, content.index(block)) + line != entry.first:
                raise ValueError(f"Misplaced badge for {entry.key}")
            entries[entry.key] = entry
            marks.append((listing, line, entry))
            expected[entry.key] += 1
    files = {path.stem: path for path in [*sources, *extra_sources]}
    if len(files) != len(set([*sources, *extra_sources])):
        raise ValueError("Ambiguous Rocq module basename")
    for badge, key in re.findall(r"Rocq(Def|Proof)\{([\w.]+)\}", article):
        module, name = key.split(".")
        entry = locate(files[module], name)
        if entry.badge != badge:
            raise ValueError(f"Wrong badge kind for {key}")
        entries[key] = entry
        expected[key] += 1
    return entries, marks, expected


def archive_path(path):
    return Path(pins[str(path.relative_to(proof))]["archive"])


def checked_files(entries):
    paths = sorted({entry.path for entry in entries.values()}, key=archive_path)
    files = {path: path.read_bytes() for path in paths}
    for path, data in files.items():
        if hashlib.sha256(data).hexdigest() != pins[str(path.relative_to(proof))]["sha256"]:
            raise ValueError(f"Badge source differs from the verified revision: {path}")
    return files


def write_sources(work, entries, marks, expected, files):
    (work/"rocq").mkdir()
    with zipfile.ZipFile(work/"Rocq-sources.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        for path, data in files.items():
            (work/"rocq"/path.name).write_bytes(data)
            member = zipfile.ZipInfo(str(archive_path(path)))
            archive.writestr(member, data, compress_type=zipfile.ZIP_DEFLATED)
    with (work/"rocq-lines.tex").open("w") as out:
        for listing, line, entry in marks:
            print(rf"\RocqLine{{{listing}}}{{{line}}}{{\Rocq{entry.badge}{{{entry.key}}}}}", file=out)
    with (work/"rocq-sources.tex").open("w") as out:
        for e in entries.values():
            print(rf"\RocqSource{{{e.key}}}{{{e.path.name}}}{{{e.first}}}{{{e.last}}}", file=out)
    with (work/"rocq-links.tsv").open("w") as out:
        for key, count in expected.items():
            print(f"rocq.{key}\t{count}", file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path)
    args = parser.parse_args()
    entries, marks, expected = collect()
    files = checked_files(entries)
    if args.build_dir:
        write_sources(args.build_dir, entries, marks, expected, files)
    print(f"{len(sources)} verbatim Rocq extracts checked; "
          f"{sum(expected.values())} badges for {len(entries)} source declarations.")
