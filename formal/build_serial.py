#!/usr/bin/env python3
"""Build the ordinary Lake targets in dependency order on small-memory hosts.

This uses Lake's normal build and trace machinery. Serial target requests keep
large independent quantum imports from compiling at the same time. The final
bare `lake build` is the same project gate used by a normal checkout.
"""
from __future__ import annotations
import datetime as dt
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

from verify_evidence import ROOT, OUT, imports, pinned_dependencies, release_sources, run


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "lake-build.json").unlink(missing_ok=True)
    (OUT / "verification.json").unlink(missing_ok=True)
    frozen_sources = release_sources()
    dependencies = pinned_dependencies()
    package_roots = [ROOT, ROOT / "vendor/QICLean"]
    seen: set[str] = set()
    ordered: list[str] = []

    def visit(name: str) -> None:
        if name in seen:
            return
        seen.add(name)
        relative = Path(*name.split(".")).with_suffix(".lean")
        source = next((p / relative for p in package_roots if (p / relative).is_file()), None)
        if source is None:
            return
        for dependency in imports(source):
            visit(dependency)
        ordered.append(name)

    visit("EntropyFluctuation")
    records = []
    # The target order is the resource control; the thread setting also limits
    # each Lean process without changing its logical or elaboration options.
    os.environ["LEAN_NUM_THREADS"] = "1"
    with open("/tmp/entropy-fluctuation-lean.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        ready = subprocess.run(["lake", "--no-build", "build"], cwd=ROOT,
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               timeout=120).returncode == 0
        pending = [] if ready else ordered
        for index, name in enumerate(pending, 1):
            print(f"[{index}/{len(ordered)}] Lake build {name}", flush=True)
            records.append({"module": name, **run(
                ["lake", "build", f"+{name}:leanArts"],
                OUT / f"lake-{name}.log", 900)})
        records.append(run(["lake", "build"], OUT / "lake-build.log", 1800))
    if release_sources() != frozen_sources:
        raise RuntimeError("Release source or verification configuration changed during the Lake build")
    if pinned_dependencies() != dependencies:
        raise RuntimeError("A pinned dependency changed during the Lake build")
    receipt = {"status": "passed", "verified_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
               "release_sources": frozen_sources,
               "pinned_dependencies": dependencies,
               "builds": records}
    (OUT / "lake-build.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print("PASS: ordinary Lake build completed.", flush=True)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    try:
        main()
    except (RuntimeError, ValueError, subprocess.SubprocessError) as error:
        print(f"LAKE BUILD FAILED: {error}", file=sys.stderr)
        sys.exit(1)
