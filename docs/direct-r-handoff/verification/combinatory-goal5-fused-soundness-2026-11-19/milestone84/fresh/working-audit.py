"""Copy registered working sources over a committed snapshot and run the unchanged audit."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

root = Path.cwd()
path = root / 'tools/check-step2-handoff.py'
spec = importlib.util.spec_from_file_location('portable', path)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
committed_snapshot = driver.snapshot

def audited_sources(checks, repo, revision, name, required, optional=()):
    base, location = committed_snapshot(checks, repo, revision, name, required, optional)
    if name != 'current':
        return base, location
    lib = driver.LIBRARY
    dune = (repo / lib / 'dune').read_bytes()
    modules = re.findall(r'^\s+([A-Za-z_][A-Za-z_0-9]*)\s*$', dune.decode().split('(alias')[0], re.M)
    paths = [lib / 'dune', driver.MANIFEST] + [lib / (mod + '.v') for mod in modules if (repo/lib/(mod+'.v')).is_file()]
    overlay = {}
    for rel in paths:
        new = (repo/rel).read_bytes()
        dest = location/rel
        if dest.exists() and dest.read_bytes() == new:
            continue
        dest.write_bytes(new)
        overlay[str(rel)] = hashlib.sha256(new).hexdigest()
    manifest = dict(base=base, overlay=overlay)
    index = json.dumps(manifest, indent=2, sort_keys=True) + '\n'
    (checks.directory/'working-snapshot.json').write_text(index)
    return base+'+overlay-sha256-'+hashlib.sha256(index.encode()).hexdigest(), location

driver.snapshot = audited_sources
driver.main()
