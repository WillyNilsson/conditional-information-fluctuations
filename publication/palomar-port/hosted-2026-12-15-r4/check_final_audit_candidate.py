from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import subprocess
import time

root = Path('/tmp/conditional-port-hosted-review-5f56070/audit-fixtures')
baseline_path = root / 'fixture-check.json'
baseline = json.loads(baseline_path.read_text())
for record in baseline['files']:
    path = root / record['path']
    assert path.stat().st_size == record['bytes']
    assert hashlib.sha256(path.read_bytes()).hexdigest() == record['sha256']
old = (root / 'positive/AuditCorrected.lean').read_text()
needle = '      let some info := fullEnv.checked.get.find? name | throwError "Cannot inspect declaration {name}"'
replacement = '''      let some exportedInfo := env.checked.get.find? name
        | throwError "Cannot inspect exported declaration {name}"
      let some info := fullEnv.checked.get.find? name
        | throwError "Cannot inspect full declaration {name}"
      unless exportedInfo.name == name && info.name == name do
        throwError "Declaration name mismatch for {name}"
      unless info.type == exportedInfo.type && info.levelParams == exportedInfo.levelParams do
        throwError "Declaration signature mismatch for {name}"'''
assert old.count(needle) == 1
candidate = old.replace(needle, replacement)
records = []
for case in ['positive', 'negative']:
    directory = root / case
    path = directory / 'AuditCorrectedFinal.lean'
    path.write_text(candidate)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(directory)
    env['LEAN_NUM_THREADS'] = '1'
    command = ['/home/agent/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean',
               '-j1', '-DautoImplicit=false', '-DwarningAsError=true', 'AuditCorrectedFinal.lean']
    started = time.monotonic()
    try:
        result = subprocess.run(command, cwd=directory, env=env, text=True, capture_output=True, timeout=30)
        code, log = result.returncode, result.stdout + result.stderr
    except subprocess.TimeoutExpired:
        code, log = None, 'Bounded final audit fixture timed out after 30 seconds.\n'
    (directory / 'corrected-final-audit.log').write_text(log)
    record = {'case': case, 'command': command, 'exit_code': code,
              'seconds': round(time.monotonic() - started, 3),
              'candidate_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
              'log_sha256': hashlib.sha256(log.encode()).hexdigest()}
    records.append(record)
    print(json.dumps(record), flush=True)
    print(log, flush=True)
    if case == 'positive':
        assert code == 0 and 'PORT_AXIOM_AUDIT_COUNT 2' in log
    else:
        assert code == 1 and 'Project axiom EntropyFluctuation.AuditFixture.forbidden_axiom' in log

report = {'checked_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(), 'status': 'passed',
          'scope': 'Final exported-audit candidate with fail-closed name/type/levelParams binding, checked on the same byte-identical positive and genuine-axiom negative fixture modules. No project build or complete source audit.',
          'baseline_fixture_report_sha256': hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
          'baseline_41_file_bindings_reverified': True,
          'final_candidate_sha256': hashlib.sha256(candidate.encode()).hexdigest(),
          'records': records,
          'unchanged_evidence_reused': ['frontend/checked/full-private constructor probes',
                                      'original exported-audit positive-case failure',
                                      'unchanged raw audit positive private-helper coverage',
                                      'unchanged raw audit genuine-axiom rejection'],
          'guard_contract': ['same exported roots', 'same collectAxioms calls', 'same allowed axiom list',
                             'missing ordinary or private declaration rejects',
                             'name, type or universe-parameter mismatch rejects',
                             'actual project axiom rejects',
                             'interface kind may differ from actual declaration kind']}
(root / 'final-fixture-check.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'report': str(root / 'final-fixture-check.json'), 'candidate_sha256': report['final_candidate_sha256']}), flush=True)
