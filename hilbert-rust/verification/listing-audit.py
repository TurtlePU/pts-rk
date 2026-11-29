"""Check that a built PDF visibly prints every numbered range in its manuscript."""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

marker = re.compile(r"^%SourceLines\{([^}]+)\}\{(\d+)\}\{(\d+)\}$", re.M)
caption = re.compile(r"\s*((?:hilbert|verify)\.\w+)\s+lines (\d+)–(\d+)\s*")
number = re.compile(r"\s*(\d+)(?:\s|$)")
ppm_header = re.compile(rb"P6\s+(?:#[^\n]*\n\s*)*(\d+)\s+(\d+)\s+255\s")
# Syntax colors in the PDF, allowing for Ghostscript's RGB rounding.
ink = [(40, 78, 120), (89, 61, 119), (135, 68, 32), (123, 49, 79), (73, 102, 89)]


def audit(paper, directory):
    for device, ext in [("txtwrite", "txt"), ("ppmraw", "ppm")]:
        subprocess.run(["gs", "-q", "-dBATCH", "-dNOPAUSE", "-r82", "-dTextAlphaBits=1",
                        "-dGraphicsAlphaBits=1", f"-sDEVICE={device}",
                        f"-sOutputFile={directory}/%03d.{ext}", str(paper.with_suffix(".pdf"))],
                       check=True)
    ranges, colors = [], []
    for page in sorted(directory.glob("*.txt")):
        lines = page.read_bytes().decode("utf-8", "replace").splitlines()
        captions = [(i, m.groups()) for i, line in enumerate(lines) if (m := caption.fullmatch(line))]
        if not captions:
            continue
        for i, (name, first, last) in captions:
            expected = range(int(first), int(last) + 1)
            got = []
            for line in lines[i + 1:]:
                if caption.fullmatch(line):
                    break
                if m := number.match(line):
                    got.append(int(m[1]))
                if len(got) == len(expected):
                    break
            assert got == list(expected), (page.name, name, first, last, got)
            ranges.append((name, first, last))
        image = page.with_suffix(".ppm").read_bytes()
        data = image[ppm_header.match(image).end():]
        counts = Counter(zip(data[::3], data[1::3], data[2::3]))
        present = sum(any(n >= 5 and max(abs(a-b) for a,b in zip(rgb, color)) <= 2
                          for rgb,n in counts.items()) for color in ink)
        assert present >= 2, (page.name, counts.most_common(8))
        colors.append(present)
    assert ranges == marker.findall(paper.read_text(encoding="utf-8"))
    total = sum(int(last) - int(first) + 1 for _, first, last in ranges)
    print(f"{paper.stem}: {len(ranges)} listings, {total} visible numbered lines, "
          f"{len(colors)} listing pages with {min(colors)}–{max(colors)} syntax colors")


for paper in map(Path, sys.argv[1:]):
    with TemporaryDirectory() as directory:
        audit(paper, Path(directory))
