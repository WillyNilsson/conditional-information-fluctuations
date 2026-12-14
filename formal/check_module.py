#!/usr/bin/env python3
"""Serialize a development check and retain its result across client resets."""
import datetime as dt
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parent
name = sys.argv[1]
timeout_seconds = int(sys.argv[2]) if len(sys.argv) > 2 else 600
if not name.startswith("EntropyFluctuation.") or not all(
        part.isidentifier() for part in name.split(".")):
    raise SystemExit("Expected a project module name")
source = root / Path(*name.split(".")).with_suffix(".lean")
target = root / ".lake/build/lib/lean" / Path(*name.split(".")).with_suffix(".olean")
if not source.is_file(): raise SystemExit(f"Missing source: {source}")
out = root.parent / "results/development"
out.mkdir(parents=True, exist_ok=True)
log = out / (name+".log")
receipt = out / (name+".json")
environment = os.environ.copy()
environment["LEAN_PATH"] = subprocess.check_output(
    ["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
binary = subprocess.check_output(["lake", "env", "which", "lean"], cwd=root, text=True).strip()
command = [binary, "-j1", "--profile", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
           "-DwarningAsError=true", "-o", str(target), str(source)]
print(f"Waiting for compiler lock: {name}", flush=True)
with open("/tmp/entropy-fluctuation-lean.lock", "w") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    marker = Path("/tmp/entropy-lean-holder")
    marker.write_text(dt.datetime.now(dt.timezone.utc).isoformat()+"\nroot-direct-"+name+"\n")
    print(f"Checking {name}", flush=True)
    started = time.monotonic()
    with log.open("w") as handle:
        process = subprocess.Popen(command, cwd=root, env=environment, stdout=handle,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=timeout_seconds)
        except BaseException:
            try: os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            process.wait()
            code = 124
        finally:
            marker.unlink(missing_ok=True)
    receipt.write_text(json.dumps({"module": name, "exit_code": code,
        "seconds": time.monotonic()-started, "command": command,
        "log": str(log)}, indent=2)+"\n")
print(log.read_text()[-18000:], flush=True)
print(f"Exit {code}: {name}", flush=True)
raise SystemExit(code)
