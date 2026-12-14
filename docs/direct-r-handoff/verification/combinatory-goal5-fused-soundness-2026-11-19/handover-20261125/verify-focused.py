"""Verify the focused archive and reconstruct the historical source digests."""
from collections import Counter
from datetime import datetime
from hashlib import sha256
import json
from pathlib import Path
import tarfile


def digest(data):
    return sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


directory = Path(__file__).resolve().parent
repository = next(p for p in directory.parents if (p / 'dune-project').is_file())
index = json.loads((directory / 'focused-receipts.json').read_bytes())
archive = directory / index['archive']['name']
require(digest(archive.read_bytes()) == index['archive']['sha256'], 'archive digest')

with tarfile.open(archive, 'r:gz') as tar:
    members = {}
    for member in tar:
        path = Path(member.name)
        require(member.isfile() and not path.is_absolute() and '..' not in path.parts, member.name)
        require(member.name not in members, member.name)
        members[member.name] = tar.extractfile(member).read()
require(len(members) == index['archive']['members'], 'archive member count')

outcomes = Counter()
versions = set()
for run in index['runs']:
    name, _, line = run['receipt'].partition('#')
    raw = members[name]
    receipt = json.loads(raw.splitlines()[int(line) - 1] if line else raw)
    command = receipt.get('command', receipt.get('cmd'))
    require(Path(command[-1]).name == run['source'], name)
    require(receipt['start'] == run['start'] and receipt['end'] == run['completion'], name)
    require(datetime.fromisoformat(receipt['end']) <= datetime.fromisoformat(index['cutoff_utc']), name)
    require(receipt['exit'] == run['exit'], name)
    require(receipt.get('source', receipt.get('source_sha256')) == run['source_sha256'], name)
    require(digest(members[run['source_bytes']]) == run['source_sha256'], name)
    require(digest(members[run['log']]) == run['log_sha256'], name)
    versions.add(run['source_sha256'])
    outcomes[str(run['exit'])] += 1
require(len(versions) == index['source_versions'], 'source version count')
require(len(index['runs']) == index['number_of_runs'], 'receipt count')
require(dict(outcomes) == index['outcomes'], 'exit count')

deltas = json.loads(members['historical/source-deltas.json'])
rebuild = json.loads(members['historical/rebuild-inputs.json'])
for milestone, result in index['historical'].items():
    if 'source_map_member' in result:
        table = members[result['source_map_member']]
    else:
        table = (directory / result['source_map_reference']).read_bytes()
        require(digest(table) == result['source_map_file_sha256'], milestone)
    sources = json.loads(table)
    require(len(sources) == result['canonical_sources'], milestone)
    for path, expected in sources.items():
        archived = deltas[milestone].get(path)
        data = members[archived] if archived else (repository / path).read_bytes()
        require(digest(data) == expected, f'{milestone} {path}')
    for path, saved in rebuild[milestone].items():
        require(digest(members[saved['member']]) == saved['sha256'], f'{milestone} {path}')
    print(f'{milestone} verified {len(sources)} canonical sources and {len(rebuild[milestone])} build inputs')
print(f"Verified {len(index['runs'])} focused receipts and {len(versions)} source versions.")
