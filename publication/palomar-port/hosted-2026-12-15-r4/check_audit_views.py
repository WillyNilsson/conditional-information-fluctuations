from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import subprocess
import time

ROOT = Path('/workspace/scratch/f1a1d7838d14/conditional-port-review')
OUT = Path('/tmp/conditional-port-hosted-review-5f56070/audit-fixtures')
LEAN = '/home/agent/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean'
original = (ROOT / 'formal/ConditionalFluctuationsAudit.lean').read_text()
assert original.count('env.find? name') == 1
corrected = original.replace('  let env ← getEnv', '  let env ← getEnv\n  let fullEnv ← liftIO <| importModules #[{ module := `ConditionalFluctuationsPort }] {}\n    (level := OLeanLevel.private)').replace('env.find? name', 'fullEnv.checked.get.find? name')
positive = '''module

@[expose] public section
namespace EntropyFluctuation.AuditFixture

private theorem hidden_witness : True := True.intro
theorem public_theorem : True := hidden_witness
def public_value : Nat := 7

end EntropyFluctuation.AuditFixture
end
'''
negative = '''module

@[expose] public section
namespace EntropyFluctuation.AuditFixture

axiom forbidden_axiom : True

end EntropyFluctuation.AuditFixture
end
'''
facade = 'module\n\npublic import Lean\npublic import EntropyFluctuation.AuditFixture\n'
probe = '''module

import all ConditionalFluctuationsPort
import Lean

open Lean Elab Command

private def kind (info : Option ConstantInfo) : String :=
  match info with
  | none => "missing"
  | some (.axiomInfo _) => "axiomInfo"
  | some (.thmInfo _) => "thmInfo"
  | some (.defnInfo _) => "defnInfo"
  | some _ => "other"

run_cmd do
  let env ← getEnv
  let fullEnv ← liftIO <| importModules #[{ module := `ConditionalFluctuationsPort }] {}
    (level := OLeanLevel.private)
  liftIO <| IO.println ("EXPORTING " ++ toString env.isExporting)
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `EntropyFluctuation.AuditFixture do continue
    for name in data.constNames do
      let record := Json.mkObj [
        ("name", toJson name.toString),
        ("frontend_kind", toJson (kind (env.find? name))),
        ("checked_kind", toJson (kind (env.checked.get.find? name))),
        ("full_private_kind", toJson (kind (fullEnv.checked.get.find? name)))]
      liftIO <| IO.println ("DECLARATION_VIEW " ++ record.compress)
'''
records = []

def run(case, label, args):
    directory = OUT / case
    env = os.environ.copy()
    env['LEAN_PATH'] = str(directory)
    env['LEAN_NUM_THREADS'] = '1'
    command = [LEAN, '-j1', '-DautoImplicit=false', '-DwarningAsError=true', *args]
    start = time.monotonic()
    try:
        result = subprocess.run(command, cwd=directory, env=env, capture_output=True, text=True, timeout=30)
        code, log = result.returncode, result.stdout + result.stderr
    except subprocess.TimeoutExpired:
        code, log = None, 'Bounded 30-second fixture command timed out.\n'
    (directory / (label + '.log')).write_text(log)
    record = {'case': case, 'stage': label, 'command': command, 'exit_code': code,
              'seconds': round(time.monotonic() - start, 3),
              'log_sha256': hashlib.sha256(log.encode()).hexdigest()}
    records.append(record)
    print(json.dumps(record), flush=True)
    if log:
        print(log, flush=True)
    return code, log

for case, source in [('positive', positive), ('negative', negative)]:
    directory = OUT / case
    (directory / 'EntropyFluctuation').mkdir(parents=True, exist_ok=True)
    (directory / 'EntropyFluctuation/AuditFixture.lean').write_text(source)
    (directory / 'ConditionalFluctuationsPort.lean').write_text(facade)
    (directory / 'AuditOriginal.lean').write_text(original)
    (directory / 'AuditCorrected.lean').write_text(corrected)
    (directory / 'ViewProbe.lean').write_text(probe)
    code, _ = run(case, 'compile-fixture', ['-o', 'EntropyFluctuation/AuditFixture.olean', 'EntropyFluctuation/AuditFixture.lean'])
    assert code == 0, 'Fixture source did not compile'
    code, _ = run(case, 'compile-facade', ['-o', 'ConditionalFluctuationsPort.olean', 'ConditionalFluctuationsPort.lean'])
    assert code == 0, 'Fixture facade did not compile'
    code, _ = run(case, 'view-probe', ['ViewProbe.lean'])
    assert code == 0, 'Declaration view probe failed'
    if case == 'positive':
        old_code, old_log = run(case, 'original-audit', ['AuditOriginal.lean'])
        assert old_code == 1 and 'Project axiom' in old_log
    new_code, new_log = run(case, 'corrected-audit', ['AuditCorrected.lean'])
    if case == 'positive':
        assert new_code == 0, 'Corrected audit still rejects genuine proved fixture'
    else:
        assert new_code == 1 and 'Project axiom EntropyFluctuation.AuditFixture.forbidden_axiom' in new_log
    raw_code, raw_log = run(case, 'unchanged-raw-audit', ['--run', str(ROOT / 'formal/ConditionalFluctuationsRawAudit.lean')])
    if case == 'positive':
        assert raw_code == 0 and 'RAW_AXIOM_AUDIT_PASSED' in raw_log and 'hidden_witness' in raw_log
    else:
        assert raw_code == 1 and 'Disallowed raw-body axiom dependency EntropyFluctuation.AuditFixture.forbidden_axiom' in raw_log

manifest = []
for path in sorted(OUT.rglob('*')):
    if path.is_file():
        manifest.append({'path': str(path.relative_to(OUT)), 'bytes': path.stat().st_size,
                         'sha256': hashlib.sha256(path.read_bytes()).hexdigest()})
report = {'checked_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(), 'status': 'passed',
          'scope': 'Tiny fresh Lean 4.35 transitive module fixtures only. The exact exported audit retains its exported root selection and collectAxioms contract while loading a separate full-private environment for declaration-kind inspection. The unchanged raw audit is executed against these fixture modules, not the proof project.',
          'original_audit_sha256': hashlib.sha256(original.encode()).hexdigest(),
          'corrected_audit_sha256': hashlib.sha256(corrected.encode()).hexdigest(),
          'raw_audit_sha256': hashlib.sha256((ROOT / 'formal/ConditionalFluctuationsRawAudit.lean').read_bytes()).hexdigest(),
          'records': records, 'files': manifest}
(OUT / 'fixture-check.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': 'passed', 'commands': len(records), 'report': str(OUT / 'fixture-check.json')}), flush=True)
