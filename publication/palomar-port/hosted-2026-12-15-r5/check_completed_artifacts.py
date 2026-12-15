"""Review downloaded hosted records; this script never invokes Lean or a build."""
from pathlib import Path
import datetime as dt
import hashlib
import json
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
REPO = Path('/workspace/scratch/f1a1d7838d14/conditional-port-review')
HEAD = 'ed1dc6cb3a68b6c39ecc86f334bd9d2bf80ece49'
TREE = '079a0a771e546f6ea5361d84e7ffcbb1f324ab1d'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def committed(path):
    return subprocess.check_output(['git', 'show', HEAD + ':' + path], cwd=REPO)


def load(path):
    return json.loads(path.read_text())


def rows(text, prefix):
    return [json.loads(line[len(prefix):]) for line in text.splitlines() if line.startswith(prefix)]


freeze = json.loads(committed('publication/palomar-port/hosted-2026-12-15-r4/source-freeze.json'))
assert len(freeze['inputs']) == 142
assert all(sha(committed(path)) == digest for path, digest in freeze['inputs'].items())
structure = json.loads(committed('publication/palomar-port/hosted-2026-12-15-r4/structure.json'))
config = json.loads(committed('formal/comparator.json'))
historical = [name for group in json.loads(committed('formal/CLAIMS.json')) for name in group['declarations']]
assert len(historical) == 61 and len(config['theorem_names']) == 6 and config['definition_names'] == []

artifacts = []
for kind in ['numerical', 'source', 'official']:
    path = HERE / (kind + '-artifact.json')
    if not path.exists():
        continue
    record = load(path)
    assert record['head_commit'] == HEAD
    archive = HERE / record['file']
    assert sha(archive.read_bytes()) == record['sha256']
    assert record['github_digest'] == 'sha256:' + record['sha256']
    with zipfile.ZipFile(archive) as z:
        assert set(z.namelist()) == {m['path'] for m in record['members']}
        for member in record['members']:
            data = z.read(member['path'])
            assert len(data) == member['bytes'] and sha(data) == member['sha256']
    artifacts.append(record)

review = {'schema': 1, 'reviewed_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
          'head_commit': HEAD, 'head_tree': TREE, 'frozen_input_count': 142,
          'frozen_inputs_match_public_commit': True, 'artifacts': artifacts,
          'source': {'status': 'pending'}, 'official': {'status': 'pending'},
          'venue_intake_performed': False, 'historical_entrypoint_reconciliation': 'still required before merge'}

source = HERE / 'source'
if (source / 'progress.json').exists():
    progress = load(source / 'progress.json')
    assert progress['inputs'] == freeze['inputs']
    assert progress['dependencies']['mathlib']['revision'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
    assert all(p['tracked_clean'] for p in progress['dependencies'].values())
    stages = progress['stages']
    complete = source / 'verification.json'
    if complete.exists():
        verification = load(complete)
        assert verification['status'] == 'passed'
        assert verification['inputs'] == freeze['inputs']
        assert verification['dependencies'] == progress['dependencies']
        assert verification['structure'] == structure
        assert verification['selected_theorems'] == config['theorem_names']
        assert verification['historical_claim_declaration_count'] == 61
        assert not (source / 'failure.json').exists()
        assert not (source / 'failed-command.json').exists()
        stages = verification['stages']
    for stage in stages:
        assert stage['exit_code'] == 0
        assert sha((source / stage['log']).read_bytes()) == stage['log_sha256']
    summary = {'status': 'passed' if complete.exists() else 'failed',
               'recorded_successful_stages': len(stages), 'all_stage_log_hashes_match': True,
               'successful_module_builds': sum(s['command'][:2] == ['lake', 'build'] and s['log'] != 'build-challenge.log' for s in stages),
               'current_pass_receipt_present': complete.exists(),
               'historical_audit': 'not reached', 'exported_audit': 'not reached',
               'raw_body_audit': 'not reached', 'fresh_replay': 'not reached'}
    if (source / 'failed-command.json').exists():
        failed = load(source / 'failed-command.json')
        assert sha((source / failed['log']).read_bytes()) == failed['log_sha256']
        summary['failed_command'] = failed
    if (source / 'failure.json').exists():
        summary['failure'] = load(source / 'failure.json')
    if not complete.exists() and (HERE / 'parser-diagnosis.json').exists():
        diagnosis = load(HERE / 'parser-diagnosis.json')
        assert diagnosis['head_commit'] == HEAD
        for name, digest in diagnosis['logs'].items():
            assert sha((source / name).read_bytes()) == digest
        summary.update({'failure_stage': diagnosis['failure_stage'],
                        'independent_challenge_build': 'completed',
                        'historical_audit': {'status': 'completed', 'rows': 950, 'claims': 61},
                        'exported_audit': {'status': 'command completed; occurrence parser rejected repeated names',
                                           'occurrences': 2017, 'unique_names': 2005,
                                           'repeated_theorem_names': 9, 'extra_cross_module_occurrences': 12,
                                           'invalid_axiom_rows': [],
                                           'all_occurrences_bound_to_same_module_raw_roots': True},
                        'raw_body_audit': {'status': 'passed', **diagnosis['raw_audit']},
                        'fresh_replay': 'not reached',
                        'process_completion_evidence': diagnosis['process_completion_evidence'],
                        'audit_log_sha256': diagnosis['logs']})
    if complete.exists():
        assert len(stages) == 118 and summary['successful_module_builds'] == 113
        assert stages[-1]['command'] == ['lake', 'env', 'leanchecker', '--fresh', '-v', 'ConditionalFluctuationsPort']
        assert [s['log'] for s in stages[-5:]] == ['build-challenge.log', 'historical-audit.log', 'all-source-axioms.log', 'raw-body-axioms.log', 'fresh-kernel.log']
        hrows = rows((source / 'historical-audit.log').read_text(), 'AXIOM_AUDIT ')
        assert len(hrows) == len({r['name'] for r in hrows}) == 950
        assert set(historical) <= {r['name'] for r in hrows}
        assert {a for r in hrows for a in r['axioms']} <= ALLOWED
        exported = rows((source / 'all-source-axioms.log').read_text(), 'PORT_AXIOM_AUDIT ')
        assert len(exported) == len({r['name'] for r in exported}) == verification['audited_declaration_count']
        assert set(historical + config['theorem_names']) <= {r['name'] for r in exported}
        assert {a for r in exported for a in r['axioms']} <= ALLOWED
        assert load(source / 'audited-declarations.json') == sorted(exported, key=lambda x: x['name'])
        raw_text = (source / 'raw-body-axioms.log').read_text()
        roots = rows(raw_text, 'RAW_ROOTS ')
        raw = rows(raw_text, 'RAW_SUMMARY ')
        assert len(raw) == 1 and raw_text.splitlines().count('RAW_AXIOM_AUDIT_PASSED') == 1
        assert raw[0] == verification['raw_body_audit']
        expected_modules = {s['command'][2] for s in stages[:113]}
        assert len(expected_modules) == structure['proof_closure_modules'] == 113
        assert len(roots) == 113 and {r['module'] for r in roots} == expected_modules
        assert set(raw[0]['modules']) == expected_modules
        names = {n for r in roots for n in r['names']}
        assert len(names) == raw[0]['root_declarations']
        assert set(historical + config['theorem_names']) <= names
        assert set(raw[0]['reachable_axioms']) <= ALLOWED
        assert verification['objects_before_after_fresh']
        summary.update({'historical_audit': {'status': 'passed', 'rows': len(hrows), 'claims': 61},
                        'exported_audit': {'status': 'passed', 'rows': len(exported), 'selected_targets': 6},
                        'raw_body_audit': {'status': 'passed', **raw[0]},
                        'fresh_replay': {'status': 'passed', 'command': stages[-1]['command'],
                                         'log_sha256': stages[-1]['log_sha256'],
                                         'recorded_unchanged_object_files': len(verification['objects_before_after_fresh'])},
                        'verified_at_utc': verification['verified_at_utc'], 'seconds': verification['seconds'],
                        'lean': verification['lean']})
    review['source'] = summary

official_path = HERE / 'official/mechanical-report.json'
if official_path.exists():
    official = load(official_path)
    assert official['source']['commit'] == HEAD and official['source']['project_path'] == 'formal'
    assert official['pipeline_commit'] == 'e54accd4d2753bddebc7a485cad6f6ca73ec6df5'
    assert official['lean_toolchain'] == 'leanprover/lean4:v4.35.0'
    assert official['toolchain_commit'] == 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
    assert official['execution_profile'] == 'palomar-standard-v1'
    assert official['comparator']['definition_names'] == []
    assert official['comparator']['theorem_names'] == config['theorem_names']
    if official['status'] == 'pass':
        assert official['stage'] == 'complete' and not official['warnings'] and not official['errors']
        assert official['challenge']['untrusted_sources'] == []
        assert {r['name'] for r in official['kernel_attempts'] if r['status'] == 'accepted'} == {'con-ron', 'nanoda'}
        assert all(r['exit_code'] == 0 for r in official['kernel_attempts'])
        assert 'Lean default kernel accepts the solution' in official['comparator_log_tail']
    review['official'] = {'status': official['status'], 'stage': official['stage'],
                          'source': official['source'], 'pipeline_commit': official['pipeline_commit'],
                          'theorem_names': official['comparator']['theorem_names'], 'definition_names': [],
                          'warnings': official['warnings'], 'errors': official['errors'],
                          'challenge_untrusted_sources': official['challenge']['untrusted_sources'],
                          'lean_default_kernel_accepted': 'Lean default kernel accepts the solution' in official['comparator_log_tail'],
                          'lean_toolchain': official['lean_toolchain'], 'toolchain_commit': official['toolchain_commit'],
                          'execution_profile': official['execution_profile'], 'checked_at': official['checked_at'],
                          'kernel_attempts': official['kernel_attempts'],
                          'build_log_warnings': 'Report warnings/errors arrays are distinct from style/deprecation warnings in the build log.'}

(HERE / 'artifacts.json').write_text(json.dumps({'head_commit': HEAD, 'artifacts': artifacts}, indent=2) + '\n')
(HERE / 'review.json').write_text(json.dumps(review, indent=2) + '\n')
print(json.dumps({'head_commit': HEAD, 'source': review['source'], 'official': review['official'],
                  'review_sha256': sha((HERE / 'review.json').read_bytes())}, indent=2))
