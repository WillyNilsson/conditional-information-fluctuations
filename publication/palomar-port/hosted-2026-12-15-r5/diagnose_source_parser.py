from pathlib import Path
import collections
import datetime as dt
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = Path('/workspace/scratch/f1a1d7838d14/conditional-port-review')
SOURCE = HERE / 'source'
HEAD = 'ed1dc6cb3a68b6c39ecc86f334bd9d2bf80ece49'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def committed(path):
    return subprocess.check_output(['git', 'show', HEAD + ':' + path], cwd=ROOT)


def rows(name, prefix):
    return [json.loads(line[len(prefix):]) for line in (SOURCE / name).read_text().splitlines()
            if line.startswith(prefix)]


progress = json.loads((SOURCE / 'progress.json').read_text())
freeze = json.loads(committed('publication/palomar-port/hosted-2026-12-15-r4/source-freeze.json'))
assert progress['inputs'] == freeze['inputs']
assert all(sha(committed(path)) == digest for path, digest in progress['inputs'].items())
assert len(progress['stages']) == 113
for stage in progress['stages']:
    assert stage['exit_code'] == 0 and sha((SOURCE / stage['log']).read_bytes()) == stage['log_sha256']
modules = {s['command'][2] for s in progress['stages']}
assert len(modules) == 113
claims = [n for group in json.loads(committed('formal/CLAIMS.json')) for n in group['declarations']]
selected = json.loads(committed('formal/comparator.json'))['theorem_names']
historical = rows('historical-audit.log', 'AXIOM_AUDIT ')
assert len(historical) == len({r['name'] for r in historical}) == 950
assert set(claims) <= {r['name'] for r in historical}
assert {a for r in historical for a in r['axioms']} <= ALLOWED
exported = rows('all-source-axioms.log', 'PORT_AXIOM_AUDIT ')
by_name = collections.defaultdict(list)
for row in exported:
    by_name[row['name']].append(row)
repeated = {n: rr for n, rr in by_name.items() if len(rr) > 1}
assert len(exported) == 2017 and len(by_name) == 2005 and len(repeated) == 9
assert len({(r['module'], r['name']) for r in exported}) == len(exported)
assert set(claims + selected) <= set(by_name)
assert {a for r in exported for a in r['axioms']} <= ALLOWED
for records in repeated.values():
    assert all(r['kind'] == 'theorem' for r in records)
    common = {k: v for k, v in records[0].items() if k != 'module'}
    assert all({k: v for k, v in r.items() if k != 'module'} == common for r in records)
exported_lines = (SOURCE / 'all-source-axioms.log').read_text().splitlines()
assert exported_lines.count('PORT_AXIOM_AUDIT_COUNT 2017') == 1
assert exported_lines.count('PORT_MODULE_COUNT 113') == 1
raw_roots = rows('raw-body-axioms.log', 'RAW_ROOTS ')
raw_summaries = rows('raw-body-axioms.log', 'RAW_SUMMARY ')
assert len(raw_summaries) == 1
raw = raw_summaries[0]
assert len(raw_roots) == 113 and {r['module'] for r in raw_roots} == modules
assert set(raw['modules']) == modules
raw_by_module = {r['module']: set(r['names']) for r in raw_roots}
raw_names = {n for r in raw_roots for n in r['names']}
assert len(raw_names) == raw['root_declarations'] == 2503
assert set(claims + selected) <= raw_names
assert all(r['name'] in raw_by_module[r['module']] for r in exported)
assert set(raw['reachable_axioms']) == ALLOWED
assert raw['reachable_declarations'] == 70007
assert raw['unsafe_declarations_included'] == raw['partial_declarations_included'] == 0
assert (SOURCE / 'raw-body-axioms.log').read_text().splitlines().count('RAW_AXIOM_AUDIT_PASSED') == 1
assert 'Build completed successfully' in (SOURCE / 'build-challenge.log').read_text()
assert not any((SOURCE / name).exists() for name in ['failed-command.json', 'fresh-kernel.log', 'verification.json'])
failure = json.loads((SOURCE / 'failure.json').read_text())
assert failure['error'] == 'Invalid or duplicate actual axiom row'
assert 'line 255, in main' in (HERE / 'source-job-152247042170.log').read_text()
lean_source = Path('/home/agent/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/Lean/Environment.lean')
record = {'schema': 1, 'observed_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
          'head_commit': HEAD, 'failure': failure, 'failure_stage': 'Python exported-row validation after all three audit commands',
          'frozen_input_count': len(freeze['inputs']), 'frozen_inputs_match': True,
          'successful_build_module_logs_verified': 113, 'independent_challenge_build_completed': True,
          'historical_rows': 950, 'historical_claims_present': 61,
          'exported_occurrences': 2017, 'exported_unique_names': 2005,
          'repeated_names': 9, 'extra_cross_module_occurrences': 12,
          'duplicate_module_name_pairs': [], 'invalid_axiom_rows': [],
          'all_repeated_records_are_theorems_and_match_except_module': True,
          'all_exported_occurrences_present_in_same_module_raw_roots': True,
          'selected_targets_present': 6, 'raw_audit': raw,
          'raw_pass_marker_present': True, 'fresh_replay_reached': False, 'final_source_pass': False,
          'process_completion_evidence': 'No failed-command receipt; exact pinned driver reaches parser line 255 after all audit run() calls return; complete exported footers and raw pass marker.',
          'logs': {name: sha((SOURCE / name).read_bytes()) for name in ['build-challenge.log', 'historical-audit.log', 'all-source-axioms.log', 'raw-body-axioms.log']},
          'repeated_records': repeated,
          'lean_importer': {'path': str(lean_source), 'sha256': sha(lean_source.read_bytes()),
                            'source_symbols': ['subsumesInfo', 'finalizeImport'],
                            'semantics': 'Generated theorem names may occur in multiple modules; subsumesInfo requires matching name/type/universe signature and compatible theorem metadata. const2ModIdx keeps the first module while the merged theorem entry may be replaced.'}}
(HERE / 'parser-diagnosis.json').write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({k: record[k] for k in ['observed_at_utc', 'failure_stage', 'successful_build_module_logs_verified', 'exported_occurrences', 'exported_unique_names', 'repeated_names', 'extra_cross_module_occurrences', 'all_exported_occurrences_present_in_same_module_raw_roots', 'fresh_replay_reached', 'final_source_pass']}, indent=2))
