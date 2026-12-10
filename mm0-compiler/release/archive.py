"""Write the same gzip archive for the same manifest and file bytes."""
import gzip
import json
from pathlib import Path
import sys
import tarfile

root, output = map(Path, sys.argv[1:])
manifest = json.loads((root / "manifest.json").read_bytes())
with output.open("xb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as zipped:
    with tarfile.open(fileobj=zipped, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for path in sorted([*manifest["files"], "manifest.json"]):
            file = root / path
            entry = tarfile.TarInfo(f"{root.name}/{path}")
            entry.size = file.stat().st_size
            entry.mode = 0o644
            with file.open("rb") as source:
                archive.addfile(entry, source)
