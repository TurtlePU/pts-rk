"""Verify the additional focused receipts from the original handover checkout."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile


def checked(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


directory = Path(__file__).resolve().parent
repo = next(p for p in directory.parents if (p / 'dune-project').is_file())
index = json.loads((directory / 'focused.json').read_bytes())
earlier = json.loads((directory.parent / 'focused-receipts.json').read_bytes())
already = {r['receipt'] for r in earlier['runs']}


def archive(path, expected):
    checked(digest(path.read_bytes()) == expected, path)
    with tarfile.open(path) as tar:
        return {member.name: tar.extractfile(member).read() for member in tar}


new_data = archive(directory / 'focused.tar.gz', index['archive_sha256'])
old_data = archive(directory / index['previous_archive'], index['previous_archive_sha256'])


def resolve(ref):
    if 'member' in ref:
        data = new_data[ref['member']]
    elif 'earlier_member' in ref:
        data = old_data[ref['earlier_member']]
    else:
        revision, path = ref['git_blob'].split(':', 1)
        checked(revision == index['git_revision'] and path.startswith('theories/self_consistency/'), path)
        data = subprocess.check_output(['git', 'cat-file', 'blob', ref['git_blob']], cwd=repo)
    checked(digest(data) == ref['sha256'], ref)
    return data


for ref in index['checkers'].values():
    resolve(ref)
for name, stage in index['canonical_builds'].items():
    resolved = {key: resolve(ref) for key, ref in stage['files'].items()}
    checked(int(resolved['exit.txt'].decode()) == stage['exit'], name)
    checked(resolved['start.txt'].decode().strip() == stage['start'], name)
    checked(resolved['end.txt'].decode().strip() == stage['completion'], name)
outcomes = Counter()
for record in index['records']:
    name = record['original_receipt']
    checked(name not in already, name)
    already.add(name)
    row = json.loads(resolve(record['receipt']))
    resolve(record['source_bytes'])
    resolve(record['log'])
    cmd = row.get('cmd', row.get('command'))
    checked(Path(cmd[-1]).name == record['source'], name)
    checked(row.get('source', row.get('source_sha256')) == record['source_bytes']['sha256'], name)
    checked(row['start'] == record['start'] and row['end'] == record['completion'], name)
    checked(row['exit'] == record['exit'], name)
    outcomes[str(row['exit'])] += 1
checked(dict(outcomes) == index['outcomes'], 'exit counts')
by_name = {r['original_receipt']: r for r in index['records']}
replay = json.loads(resolve(index['completed_replay']))
for module, root in replay['roots'].items():
    record = by_name['indexed-allocation-check/' + root['record']]
    checked(record['source'] == module + '.v' and root['source'] == record['source_bytes']['sha256'], module)
    checked(resolve(record['log']).splitlines().count(b'Closed under the global context') == root['closed'], module)
print(f"Verified {len(index['records'])} additional focused receipts.")
print(f"Verified {len(index['canonical_builds'])} canonical Dune stage receipts.")
