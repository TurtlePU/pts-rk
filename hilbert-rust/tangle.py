"""Recover the three Rust inputs from the numbered listings in the manuscript."""
import argparse
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
FILES = ("hilbert.rs", "hilbert.table", "verify.rs")
MARK = re.compile(rb"%SourceLines\{([^{}]+)\}\{(\d+)\}\{(\d+)\}")


def listings(paper):
    files = {name: [] for name in FILES}
    lines = iter(paper.read_bytes().splitlines(keepends=True))
    for line in lines:
        if not line.startswith(b"%SourceLines"):
            continue
        match = MARK.fullmatch(line.rstrip(b"\r\n"))
        if not match:
            raise ValueError(f"malformed listing marker {line!r}")
        name, first, last = match.groups()
        name = name.decode("ascii")
        if name not in files or int(first) != len(files[name]) + 1 or int(last) < int(first):
            raise ValueError(f"unexpected file or line range at {line!r}")
        if next(lines, b"").rstrip(b"\r\n") != b"~~~~rust":
            raise ValueError(f"missing opening fence at {name}:{int(first)}")
        for body_line in lines:
            if body_line.rstrip(b"\r\n") == b"~~~~":
                break
            files[name].append(body_line)
        else:
            raise ValueError(f"missing closing fence at {name}:{int(first)}")
        if len(files[name]) != int(last):
            raise ValueError(f"line count disagrees with {line!r}")
    if not all(files.values()):
        raise ValueError("missing a source file in the manuscript")
    return {name: b"".join(body) for name, body in files.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, default=HERE / "Hilbert-PTS-rk.tex")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="compare to the files beside the paper")
    mode.add_argument("--out", type=Path, help="write the extracted sources to this directory")
    args = parser.parse_args()
    for name, data in listings(args.paper).items():
        if args.check:
            if (args.paper.parent / name).read_bytes() != data:
                parser.exit(1, f"{name} differs from the manuscript\n")
        else:
            args.out.mkdir(parents=True, exist_ok=True)
            (args.out / name).write_bytes(data)
        print(f"{name}  {len(data.splitlines())} lines")
