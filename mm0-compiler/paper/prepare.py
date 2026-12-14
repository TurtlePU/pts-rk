"""Bind the manuscript's listings and badges to the audited Rocq revisions."""
import hashlib
import json
from pathlib import Path
import re
from badges import collect, write_sources
import sys
import zipfile

paper = Path(__file__).resolve().parent
repo = paper.parent / "rocq"
work = Path(sys.argv[1])
article = paper / "hilbert-roundtrip.LaTeX.md"
hashes = json.loads((paper / "sources.json").read_text())
sources = {Path(name).stem: repo / name for name in hashes
           if name.startswith("theories/mm0_compiler/") and name.endswith(".v")}
text = article.read_text()
blocks = re.findall(r"^```coq\n(.*?)\n```$", text, re.M | re.S)
listing_sources = []
for block in blocks:
    matches = [p for p in sources.values() if block + "\n" in p.read_text()]
    if len(matches) != 1:
        raise ValueError(f"Expected one audited source for {block.splitlines()[0]}")
    listing_sources.append(matches[0])
modules = re.findall(r"Rocq(?:Proof|Def)\{(\w+)\.", text)
entries, marks, expected = collect(
    article, listing_sources, [sources[m] for m in set(modules)], True)
files = {p: p.read_bytes() for p in sorted({e.path for e in entries.values()})}
for path, data in files.items():
    if hashlib.sha256(data).hexdigest() != hashes[str(path.relative_to(repo))]:
        raise ValueError(f"Source differs from kernel-checked revision: {path}")
write_sources(work, entries, marks, expected, files)

# Include the actual worked example so the reader can replay both verifiers.
examples = paper.parent / "fixtures/roundtrip"
digests = {name: digest for digest, name in
           (line.split() for line in (examples / "SHA256SUMS").read_text().splitlines())}
with zipfile.ZipFile(work / "Rocq-sources.zip", "a") as out:
    for name in ("expected.bin", "theorem.mm0", "theorem.mmb"):
        key = "from-redex/" + name
        data = (examples / key).read_bytes()
        if hashlib.sha256(data).hexdigest() != digests[key]:
            raise ValueError(key)
        out.writestr(zipfile.ZipInfo("example/" + name), data, compress_type=zipfile.ZIP_DEFLATED)
print(f"{len(blocks)} exact Rocq extracts, {len(files)} verified source files and three example files.")
