"""Locate the article’s Rocq declarations and build the linked source appendix."""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re
import zipfile

proof = Path(__file__).resolve().parents[1] / "rocq"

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


def locate(path, name, full_definitions=False):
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
        if full_definitions and ended and kind not in proof_kinds and i + 1 < len(lines) and lines[i+1].lstrip().startswith("Proof."):
            for j in range(i+1, len(lines)):
                if re.search(r"\b(?:Qed|Defined)\.\s*$", lines[j]):
                    return Entry(path, name, kind, first + 1, j + 1)
            raise ValueError(f"Unterminated proof of {name} in {path}")
        if ended:
            return Entry(path, name, kind, first + 1, i + 1)
    raise ValueError(f"Missing end of {path}:{name}")


def collect(article, sources, extra_sources, full_definitions=False):
    article = article.read_text()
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
            entry = locate(path, match[2], full_definitions)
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
        entry = locate(files[module], name, full_definitions)
        if entry.badge != badge:
            raise ValueError(f"Wrong badge kind for {key}")
        entries[key] = entry
        expected[key] += 1
    return entries, marks, expected


def write_sources(work, entries, marks, expected, files):
    (work/"rocq").mkdir()
    with zipfile.ZipFile(work/"Rocq-sources.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        for path, data in files.items():
            (work/"rocq"/(path.stem+".v")).write_bytes(data)
            member = zipfile.ZipInfo(str(path.relative_to(proof)))
            archive.writestr(member, data, compress_type=zipfile.ZIP_DEFLATED)
    with (work/"rocq-lines.tex").open("w") as out:
        for listing, line, entry in marks:
            print(rf"\RocqLine{{{listing}}}{{{line}}}{{\Rocq{entry.badge}{{{entry.key}}}}}", file=out)
    with (work/"rocq-sources.tex").open("w") as out:
        for e in entries.values():
            filename = e.path.stem + ".v"
            print(rf"\RocqSource{{{e.key}}}{{{filename}}}{{{e.first}}}{{{e.last}}}", file=out)
    with (work/"rocq-links.tsv").open("w") as out:
        for key, count in expected.items():
            print(f"rocq.{key}\t{count}", file=out)
