"""Write a JAR with deterministic entry order and metadata, preserving member bytes."""
import sys
from zipfile import ZIP_DEFLATED, ZIP_STORED, ZipFile, ZipInfo

with ZipFile(sys.argv[1]) as source, ZipFile(sys.argv[2], "x") as target:
    names = source.namelist()
    if len(set(names)) != len(names):
        raise ValueError("Duplicate member in JAR")
    # JarInputStream reads the manifest before the class entries.
    for name in sorted(names, key=lambda n: (n != "META-INF/MANIFEST.MF", n)):
        entry = ZipInfo(name, (1980, 1, 2, 0, 0, 0))
        entry.create_system = 3
        entry.external_attr = (0o40755 if entry.is_dir() else 0o100644) << 16
        method = ZIP_STORED if entry.is_dir() else ZIP_DEFLATED
        target.writestr(entry, source.read(name), compress_type=method, compresslevel=6)
