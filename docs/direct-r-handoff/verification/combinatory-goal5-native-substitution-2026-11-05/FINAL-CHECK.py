"""Read-only durable-evidence and final live-source postcheck.
The compiler/kernel results are required inputs, not replaced by this script.
"""
from pathlib import Path
import datetime, hashlib, json, subprocess

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[3]
def read(path): return json.loads(path.read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def manifest(directory, name='manifest.json'):
    data = read(directory / name)
    for rel, digest in data.items():
        assert sha(directory / rel) == digest, ('artifact changed', directory, rel)
    return len(data)

audit = BASE / 'acceptance'
result = read(audit / 'final.json')
assert result['accepted'] and result['all_public_closed']
assert result['public_declarations'] == len(read(BASE / 'runner/expected-coverage.json'))
required_sources = read(BASE / 'runner/dependency-sources.json') | read(BASE / 'runner/candidate-sources.json')
assert result['compiled_sources'] == len(required_sources)
assert read(audit / 'compiled-sources.json') == required_sources
assert result['recursive_vm_kernel'] and result['pristine_inventory_exact']
assert not result['additional_live_proofs_not_in_this_audit']
assert result['registration']['exact_authorized_line_insertions']
assert (audit / 'inventory.txt').read_bytes() == (audit / 'pristine-inventory.txt').read_bytes()
counts = {'acceptance': manifest(audit)}
ref = read(audit / 'runner-reference.json')
runner = ROOT / ref['path']
assert runner.resolve() == (BASE / 'runner').resolve()
assert sha(runner / 'runner-hashes.json') == ref['manifest_sha256']
counts['runner'] = manifest(runner, 'runner-hashes.json')
recovery = result['kernel_recovery']
recovery_dir = ROOT / recovery['directory']
assert recovery_dir.resolve() == (BASE / 'kernel-recovery').resolve()
assert sha(recovery_dir / 'recovery-hashes.json') == recovery['manifest_sha256']
assert recovery['original_runner_manifest_sha256'] == ref['manifest_sha256']
counts['kernel_recovery'] = manifest(recovery_dir, 'recovery-hashes.json')
for rel, digest in recovery['original_failed_stage'].items():
    assert sha(audit / rel) == digest
assert result['original_failed_kernel'] == read(audit / 'kernel.result.json')
assert result['original_failed_kernel']['exit'] == read(audit / 'kernel.retrieved.json')['exit'] == 1
assert result['stages']['kernel']['stage'] == 'kernel-corrected'
for rel, data in read(audit / 'source-map.json').items():
    assert sha(audit / data['archive']) == data['sha256'], ('source reference', rel)
counts['source_references'] = len(read(audit / 'source-map.json'))
for stage in ('fresh', 'kernel', 'pristine-build', 'pristine-kernel'):
    assert result['stages'][stage]['exit'] == 0
    actual_stage = result['stages'][stage]['stage']
    assert actual_stage == ('kernel-corrected' if stage == 'kernel' else stage)
    assert read(audit / (actual_stage + '.retrieved.json'))['exit'] == 0
    assert result['stages'][stage]['post_stage_verification'] == 'pass'

prior = read(audit / 'baseline/prior-proofs.json')
candidates = read(runner / 'candidate-sources.json')
assert len(prior) == 1783 and len(candidates) == 10 and not (prior.keys() & candidates.keys())
expected = prior | candidates
actual = {str(p.relative_to(ROOT)) for p in (ROOT / 'theories').rglob('*')
          if p.is_file() and p.suffix in ('.v', '.agda')}
assert actual == set(expected)
for rel, digest in expected.items():
    assert sha(ROOT / rel) == digest, ('live proof drift', rel)
for rel, digest in read(audit / 'compiled-sources.json').items():
    assert sha(ROOT / rel) == digest
assert sha(ROOT / 'theories/self_consistency/dune') == result['registration']['live_dune_sha256']
for name, args in [('head', ['rev-parse', 'HEAD']),
                   ('index', ['ls-files', '--stage', '-z']),
                   ('staged', ['diff', '--cached', '--binary']),
                   ('proofdiff', ['diff', '--binary', '--', 'theories/**/*.v', 'theories/*.v'])]:
    data = subprocess.check_output(['git', *args], cwd=ROOT)
    assert hashlib.sha256(data).hexdigest() == (audit / 'baseline' / (name + '.before.sha256')).read_text().strip()
for name in ['worker-native', 'worker-consumer', 'worker-realization',
             'runner-review', 'review/dune-alias']:
    counts[name] = manifest(BASE / name)
note = BASE / 'note'
counts['note'] = manifest(note, 'artifacts.json')
counts['note_final_candidate'] = manifest(note, 'addendum-artifacts.json')
addendum = read(note / 'final-candidate-addendum.json')
assert sha(ROOT / addendum['source']) == addendum['final_sha256'] == candidates[addendum['source']]
note_result = read(note / 'audit.json')
assert note_result['status'] == 'pass' and note_result['all_pages_rendered']
note_inputs = read(note / 'proof-baseline.json')
assert len(note_inputs) == 2257
for rel, digest in note_inputs.items():
    current_digest = sha(ROOT / rel)
    if rel == addendum['source']:
        assert digest == addendum['note_launch_sha256'] and current_digest == addendum['final_sha256']
    else:
        assert current_digest == digest, ('note proof input drift', rel)
assert note_result['build']['exit'] == note_result['inspection']['exit'] == 0
assert sha(ROOT / 'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.tex') == note_result['source_sha256']
assert sha(ROOT / 'theories/CombinatoryLogic-rk/CombinatoryPTS-rk.pdf') == note_result['pdf_sha256']
print(json.dumps({
    'at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'accepted': True, 'verified_artifacts': counts,
    'all_live_proofs_accounted_and_unchanged': len(expected),
    'head_index_staged_proofdiff_unchanged': True,
    'live_registration_unchanged': True, 'note_source_and_pdf_exact': True,
    'script_sha256': sha(Path(__file__)),
    'scope': 'Ten native selected-occurrence/list modules and current note; general Analysis/forward Valid transport and internal consistency remain open.'
}, indent=2))
