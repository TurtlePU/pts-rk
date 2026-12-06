"""Verify the paper's Rocq listings, badge destinations and pinned attachments."""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
import zipfile


PAPER = Path(__file__).resolve().parent
PROOF = PAPER.parent / "theories/internal_consistency"
CURRENT = """
HornInternalSoundness NativeProofCodes ExplicitBinaryProofs ExplicitBinaryProofs ExplicitBinaryProofs
ArithmeticCheckerArithmetization ArithmeticCheckerArithmetization Observation ArithmeticCutCheckerTrace
Endpoint Sequent Ports Sheet Witness Export Frontier Query Query Export Export Observer Proposition
Public Public Rectangle WindowSearch Reading Reading Bounded Cover WindowWitness WindowWitness
DirectStatement DirectStatement
""".split()
ARCHIVED = """
NativeProofCodes ExplicitBinaryProofs ExplicitBinaryProofs ExplicitBinaryProofs ArithmeticCheckerArithmetization
Trace Use ArithmeticCutCheckerTrace Endpoint EAHReverseTranslation HConsistencyNativeComplete Trace
Direct Instance Reading Reading Reading Inference Diagram Diagram Specialize Trace Witness Witness Witness
DirectRFirstOrder DirectRFirstOrder DirectRTheorem7 Use Witness Use Use
""".split()
DECLARATION = re.compile(r"^(Definition|Fixpoint|Inductive|Instance|Lemma|Theorem|Example) (\w+)", re.M)
PROOF_END = re.compile(r"\b(?:Qed|Defined)\.\s*$")


@dataclass(frozen=True)
class Entry:
    module: str
    name: str
    badge: str
    first: int
    last: int

    @property
    def key(self):
        return f"{self.module}.{self.name}"


def locate(module, content, name, full_definitions):
    lines = content.splitlines()
    starts = [(i, m[1]) for i, line in enumerate(lines)
              if (m := DECLARATION.match(line)) and m[2] == name]
    if len(starts) != 1:
        raise ValueError(f"Expected one declaration of {module}.{name}")
    first, kind = starts[0]
    badge = "Proof" if kind in {"Theorem", "Lemma", "Example"} else "Def"
    for i in range(first, len(lines)):
        if i > first and DECLARATION.match(lines[i]):
            break
        if badge == "Proof":
            ended = PROOF_END.search(lines[i])
        else:
            ended = lines[i].rstrip().endswith(".")
        if ended:
            if (badge == "Def" and full_definitions and i + 1 < len(lines)
                    and lines[i + 1].lstrip().startswith("Proof.")):
                for j in range(i + 1, len(lines)):
                    if PROOF_END.search(lines[j]):
                        return Entry(module, name, badge, first + 1, j + 1)
                raise ValueError(f"Unterminated proof of {module}.{name}")
            return Entry(module, name, badge, first + 1, i + 1)
    raise ValueError(f"Missing end of {module}.{name}")


def verified(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path}")
    return data


def edition(archived):
    if archived:
        pins = json.loads((PAPER / "badge-sources.json").read_text())
        return PAPER / "archive/h-r/Internal-consistency.tex", ARCHIVED, pins, {}
    manifest = json.loads((PAPER / "badge-sources-current.json").read_text())
    pins = {}
    for line in (PROOF / manifest["source_table"]).read_text(encoding="utf-8").splitlines():
        if line.startswith("#"):
            continue
        member, local, module, digest = line.split("\t")
        if local in pins:
            raise ValueError(f"Duplicate packaged source in {manifest['source_table']}: {local}")
        pins[local] = {"archive": member, "sha256": digest,
                       "module": manifest["module_aliases"].get(module, Path(local).stem)}
    return PAPER / "internal-consisteny.tex", CURRENT, pins, manifest["certificate"]


def collect(article, order, pins, certificates, archived):
    modules, members = {}, {}
    for local, pin in sorted(pins.items(), key=lambda item: item[1]["archive"]):
        module = pin.get("module", Path(local).stem)
        member = pin["archive"]
        if module in modules or member in members:
            raise ValueError(f"Duplicate module or archive path for {local}")
        members[member] = verified(PROOF / local, pin["sha256"])
        modules[module] = members[member].decode("utf-8")
    for member in ("certificate/t.bin", "certificate/K.bin", "certificate/witness.bin"):
        if not archived:
            members[member] = verified(PAPER / member, certificates[member])

    article = article.read_text(encoding="utf-8")
    blocks = re.findall(r"^```coq\n(.*?)\n```$", article, re.M | re.S)
    if len(blocks) != len(order):
        raise ValueError(f"Found {len(blocks)} extracts for {len(order)} listed sources")
    entries, marks, expected = {}, [], Counter()
    for listing, (block, module) in enumerate(zip(blocks, order), 1):
        content = modules[module]
        if content.count(block + "\n") != 1:
            raise ValueError(f"Cannot identify verbatim extract {listing} in {module}")
        start = content.count("\n", 0, content.index(block + "\n"))
        matches = list(DECLARATION.finditer(block))
        if not matches:
            raise ValueError(f"No badge target for extract {listing}")
        for match in matches:
            entry = locate(module, content, match[2], not archived)
            line = block.count("\n", 0, match.start()) + 1
            if start + line != entry.first:
                raise ValueError(f"Misplaced badge for {entry.key}")
            entries[entry.key] = entry
            marks.append((listing, line, entry))
            expected[entry.key] += 1
    for badge, key in re.findall(r"Rocq(Def|Proof)\{([\w.]+)\}", article):
        module, name = key.split(".")
        entry = locate(module, modules[module], name, not archived)
        if entry.badge != badge:
            raise ValueError(f"Wrong badge kind for {key}")
        entries[key] = entry
        expected[key] += 1
    used = {entry.module for entry in entries.values()}
    if used != modules.keys():
        raise ValueError(f"Pinned sources without badge references: {sorted(modules.keys() - used)}")
    return modules, members, entries, marks, expected


def write_sources(work, modules, members, entries, marks, expected):
    (work / "rocq").mkdir()
    for module, content in modules.items():
        (work / "rocq" / f"{module}.v").write_bytes(content.encode("utf-8"))
    with zipfile.ZipFile(work / "Rocq-sources.zip", "w") as archive:
        for member, data in members.items():
            info = zipfile.ZipInfo(member)
            info.create_system = 3
            info.external_attr = 0o600 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
    with (work / "rocq-lines.tex").open("w", encoding="utf-8") as out:
        for listing, line, entry in marks:
            print(rf"\RocqLine{{{listing}}}{{{line}}}{{\Rocq{entry.badge}{{{entry.key}}}}}", file=out)
    with (work / "rocq-sources.tex").open("w", encoding="utf-8") as out:
        for e in entries.values():
            print(rf"\RocqSource{{{e.key}}}{{{e.module}.v}}{{{e.first}}}{{{e.last}}}", file=out)
    with (work / "rocq-links.tsv").open("w", encoding="utf-8") as out:
        for key, count in expected.items():
            print(f"rocq.{key}\t{count}", file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path)
    editions = parser.add_mutually_exclusive_group()
    editions.add_argument("--archived", action="store_true", help="check the archived H/R edition")
    editions.add_argument("--updated", action="store_true", help="check the current edition (default)")
    args = parser.parse_args()
    article, order, pins, certificates = edition(args.archived)
    result = collect(article, order, pins, certificates, args.archived)
    expected = result[-1]
    if args.build_dir:
        write_sources(args.build_dir, *result)
    print(f"{len(order)} verbatim Rocq extracts checked; "
          f"{sum(expected.values())} badges for {len(expected)} source declarations.")
