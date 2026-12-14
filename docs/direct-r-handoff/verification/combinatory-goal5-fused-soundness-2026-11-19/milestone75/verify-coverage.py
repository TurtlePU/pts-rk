"""Read the published milestone receipts and independently verify report and kernel coverage."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import tarfile

directory = Path(__file__).resolve().parent
milestone = directory.name
library = {
    'theories': 'PTSrk',
    'theories/NormalizationComplexity': 'PTSrk.NormalizationComplexity',
    'theories/Interpretation_of_R': 'Interpretation_of_R',
    'theories/self_consistency': 'PTSrk.SelfConsistency',
}


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def logged(directory, name):
    receipt = json.loads((directory / (name + '.json')).read_bytes())
    output = gzip.decompress((directory / (name + '.log.gz')).read_bytes())
    expect(receipt['exit'] == 0 and sha256(output).hexdigest() == receipt['log_sha256'], name)
    return receipt, output


build, compiled = logged(directory, milestone + '-build')
kernel, checked = logged(directory, milestone + '-kernel')
upstream, pristine = logged(directory.parent / 'milestone2', 'pristine-kernel')
declarations = json.loads((directory / 'audit-declarations.json').read_text())
marker = rb'^BEGIN (\S+)\nClosed under the global context\nEND \1$'
reported = [name.decode() for name in re.findall(marker, compiled, re.M)]
expect(reported == declarations, 'closed declaration coverage')
expect(len(set(reported)) == len(reported), 'duplicate declaration')
roots = json.loads((directory / 'roots.json').read_text())
source_map = json.loads((directory / 'source-map.json').read_text())
prior = directory.parent / 'handover-20261125'
prior_index = json.loads((prior / 'focused-receipts.json').read_bytes())
archive = prior / prior_index['archive']['name']
expect(sha256(archive.read_bytes()).hexdigest() == prior_index['archive']['sha256'], 'focused archive digest')
with tarfile.open(archive) as archived:
    captured = prior_index['historical'][milestone]['source_map_member']
    expect(json.load(archived.extractfile(captured)) == source_map, 'canonical source map at the focused cutoff')
objects = {'PTSrk.SelfConsistency.FusedConsistencyAudit'}
for path in map(Path, source_map):
    objects.add(library[str(path.parent)] + '.' + path.stem)

names = [name.decode() for name in re.findall(rb'^Checking library: ([^\s]+)$', checked, re.M)]
expect(len(set(names)) == len(names), 'duplicate kernel check')
expected_roots = {'PTSrk.SelfConsistency.' + root for root in roots}
expect(expected_roots.issubset(objects), 'canonical root coverage')
project = {name for name in names if name.startswith(('PTSrk.', 'Interpretation_of_R.'))}
expect(project == objects, 'recursive canonical object coverage')

footer = b'CONTEXT SUMMARY\n'
for log in (checked, pristine):
    expect(log.count(footer) == 1 and b'Modules were successfully checked' in log, 'complete kernel check')
current_footer = footer + checked.split(footer)[1]
pristine_footer = footer + pristine.split(footer)[1]
expect(current_footer == pristine_footer, 'full pristine recursive context')
result = dict(canonical_sources=len(source_map), objects=len(project), roots=len(roots),
              closed_declarations=len(reported), recursive_libraries=len(names),
              external_libraries=len(names)-len(project), pristine_footer_identical=True,
              matches_focused_source_map=True,
              full_footer_sha256=sha256(current_footer).hexdigest(),
              build_seconds=build['seconds'], kernel_seconds=kernel['seconds'],
              upstream_kernel_log_sha256=upstream['log_sha256'])
print(json.dumps(result, indent=2, sort_keys=True))
