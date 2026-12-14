#!/usr/bin/env python3
"""Rebuild the proof package sequentially and audit all recursive axioms.

Uses the actual package elaboration settings. Own and vendored proof sources
are always rebuilt. Pinned Mathlib cache files may be reused; missing imports
are compiled from their checked-out sources. No proof placeholders are allowed.
"""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import tomllib

ROOT = Path(__file__).resolve().parent
OUT = ROOT.parent / "results" / "formal"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OWN_FLAGS = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3", "-DwarningAsError=true"]
QIC_FLAGS = ["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
MATHLIB_FLAGS = ["-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def release_sources() -> dict[str, str]:
    """Bind the build, audit configuration and vendored provenance together."""
    paths = set((ROOT / "EntropyFluctuation").glob("*.lean"))
    paths.update(ROOT / name for name in [
        "EntropyFluctuation.lean", "AuditAll.lean", "CLAIMS.json",
        "lakefile.toml", "lake-manifest.json", "lean-toolchain",
        "verify_evidence.py", "verify.sh", "build_serial.py", "cache_roots.py"])
    vendor = ROOT / "vendor/QICLean"
    paths.update(p for p in vendor.rglob("*") if p.is_file()
                 and ".lake" not in p.relative_to(vendor).parts
                 and (p.suffix in {".lean", ".toml", ".json", ".patch", ".md"}
                      or p.name in {"lean-toolchain", "LICENSE"}))
    return {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)}


def pinned_dependencies() -> dict[str, dict[str, str | bool]]:
    """Check every Git dependency against the lockfile, including tactic packages."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    records = {}
    for entry in manifest["packages"]:
        if entry["type"] != "git":
            continue
        checkout = ROOT / manifest["packagesDir"] / entry["name"]
        head = subprocess.check_output(
            ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        if head != entry["rev"]:
            raise RuntimeError(f"Dependency {entry['name']} differs from its pinned revision: {head}")
        if subprocess.check_output(
                ["git", "-C", str(checkout), "status", "--porcelain"], text=True).strip():
            raise RuntimeError(f"Dependency {entry['name']} has modified or untracked sources")
        records[entry["name"]] = {"revision": head, "url": entry["url"], "clean": True}
    if records.get("mathlib", {}).get("revision") != MATHLIB_REV:
        raise RuntimeError("Mathlib lockfile revision differs from the stated proof baseline")
    return records


def strip_comments(text: str, strings: bool = False) -> str:
    """Preserve newlines while removing nested Lean comments and optional strings."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == "/-": depth += 1; i += 2; continue
            if pair == "-/": depth -= 1; i += 2; continue
            out.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if quoted:
            if text[i] == "\\" and i+1 < len(text):
                out.append("  " if strings else text[i:i+2]); i += 2; continue
            if text[i] == '"': quoted = False
            out.append(" " if strings and text[i] != "\n" else text[i]); i += 1; continue
        if pair == "/-": depth = 1; i += 2; continue
        if pair == "--":
            end = text.find("\n", i)
            if end < 0: break
            out.append("\n"); i = end+1; continue
        if text[i] == '"': quoted = True
        out.append(" " if strings and text[i] == '"' else text[i]); i += 1
    if depth or quoted:
        raise ValueError("Unclosed source comment or string")
    return "".join(out)


def imports(path: Path) -> list[str]:
    found = []
    for raw in strip_comments(path.read_text()).splitlines():
        line = raw.strip()
        if not line or line in {"module", "prelude"}: continue
        match = re.fullmatch(r"(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
        if match is None: break
        found += re.findall(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*", match[1])
    return found


def package_flags(package: Path) -> list[str]:
    """Use each package's settings, including when a cached import is missing."""
    if package == ROOT: return OWN_FLAGS
    if package == ROOT / "vendor/QICLean": return QIC_FLAGS
    if package.name == "mathlib": return MATHLIB_FLAGS
    config = package / "lakefile.toml"
    if not config.is_file(): return []
    options = tomllib.loads(config.read_text()).get("leanOptions", {})
    result = []
    def flatten(prefix: str, values: dict):
        for key, value in values.items():
            name = prefix+key
            if isinstance(value, dict): flatten(name+".", value)
            else:
                encoded = str(value).lower() if isinstance(value, bool) else str(value)
                result.append(f"-D{name}={encoded}")
    flatten("", options)
    return result


def run(command: list[str], log: Path, timeout: int) -> dict:
    started = time.monotonic()
    with log.open("w") as handle:
        process = subprocess.Popen(command, cwd=ROOT, stdout=handle,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=timeout)
        except BaseException:
            try: os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError: pass
            try: process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                try: os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError: pass
                process.wait()
            raise
    record = {"command": command, "exit_code": code,
              "seconds": round(time.monotonic()-started, 3), "log": log.name,
              "log_sha256": digest(log)}
    if code:
        print(log.read_text()[-20000:], file=sys.stderr)
        raise RuntimeError(f"Command exited {code}; see {log}")
    return record


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--module-timeout", type=int, default=600)
    parser.add_argument("--kernel-timeout", type=int, default=3600)
    parser.add_argument("--rebuild-mathlib", action="store_true",
                        help="also rebuild every Mathlib import instead of using its pinned cache")
    parser.add_argument("--resume", action="store_true",
                        help="reuse successful interrupted-run rebuilds only if source, dependency, log and artifact hashes match")
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "verification.json").unlink(missing_ok=True)
    (OUT / "failure.json").unlink(missing_ok=True)
    frozen_sources = release_sources()
    lake_receipt_path = OUT / "lake-build.json"
    if not lake_receipt_path.is_file():
        raise RuntimeError("Run python3 build_serial.py first: the ordinary Lake build has no receipt")
    lake_receipt = json.loads(lake_receipt_path.read_text())
    if (lake_receipt.get("status") != "passed"
            or lake_receipt.get("release_sources") != frozen_sources
            or not lake_receipt.get("builds")
            or lake_receipt["builds"][-1].get("command") != ["lake", "build"]
            or any(record.get("exit_code") != 0 for record in lake_receipt["builds"])):
        raise RuntimeError("The ordinary Lake build receipt does not match this frozen release; rerun build_serial.py")
    package_roots = [ROOT, ROOT / "vendor/QICLean", *sorted((ROOT / ".lake/packages").iterdir())]
    dependencies = pinned_dependencies()
    if lake_receipt.get("pinned_dependencies") != dependencies:
        raise RuntimeError("The ordinary Lake build dependency snapshot does not match; rerun build_serial.py")
    head = dependencies["mathlib"]["revision"]
    # Resolve the exact Lake environment once. Invoke Lean directly so that a
    # timed-out wrapper cannot leave an untracked compiler child behind.
    os.environ["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    lean_binary = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=ROOT, text=True).strip()
    checker_binary = subprocess.check_output(
        ["lake", "env", "which", "leanchecker"], cwd=ROOT, text=True).strip()
    resolved, ordered, seen = {}, [], set()

    def resolve(name: str):
        if name in resolved: return resolved[name]
        relative = Path(*name.split(".")).with_suffix(".lean")
        for package in package_roots:
            source = package / relative
            if source.is_file():
                value = (package, source, package / ".lake/build/lib/lean" / relative.with_suffix(".olean"))
                resolved[name] = value
                return value
        if name.split(".")[0] in {"Init", "Lean", "Lake", "Std"}:
            resolved[name] = None
            return None
        raise RuntimeError(f"Missing imported source: {name}")

    def visit(name: str):
        if name in seen: return
        seen.add(name)
        item = resolve(name)
        if item is None: return
        for dependency in imports(item[1]): visit(dependency)
        ordered.append(name)

    visit("EntropyFluctuation")
    declared_modules = {"EntropyFluctuation." + p.stem for p in (ROOT / "EntropyFluctuation").glob("*.lean")}
    orphaned = sorted(declared_modules - seen)
    if orphaned: raise RuntimeError(f"Modules omitted from root import: {orphaned}")
    owned = []
    for name in ordered:
        package, source, target = resolve(name)
        if package in package_roots[:2]:
            tokens = strip_comments(source.read_text(), strings=True)
            bad = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", tokens)
            if bad: raise RuntimeError(f"Unproved or externally evaluated proof token in {source}: {bad}")
            owned.append({"module": name, "source": str(source.relative_to(ROOT)),
                          "sha256": digest(source)})
    records = []
    checkpoint = OUT / "progress.json"
    resumed = {}
    if args.resume and checkpoint.is_file():
        previous = json.loads(checkpoint.read_text())
        if (previous.get("release_sources") == frozen_sources
                and previous.get("pinned_dependencies") == dependencies):
            resumed = {record["module"]: record for record in previous.get("builds", [])
                       if "module" in record and record.get("exit_code") == 0}

    def save_progress(phase: str) -> None:
        temporary = checkpoint.with_suffix(".tmp")
        temporary.write_text(json.dumps({"phase": phase, "release_sources": frozen_sources,
            "pinned_dependencies": dependencies, "builds": records}, indent=2)+"\n")
        temporary.replace(checkpoint)

    save_progress("rebuilding")
    for number, name in enumerate(ordered, 1):
        package, source, target = resolve(name)
        fresh = package in package_roots[:2]
        if not fresh and target.exists() and not args.rebuild_mathlib: continue
        target.parent.mkdir(parents=True, exist_ok=True)
        flags = package_flags(package)
        command = [lean_binary, "-j1", "--profile", *flags, "--root", str(package), "-o", str(target), str(source)]
        old = resumed.get(name)
        if (old is not None and old.get("command") == command and target.exists()
                and old.get("artifact_sha256") == digest(target)
                and old.get("source_sha256") == digest(source)
                and (OUT / old["log"]).is_file()
                and old.get("log_sha256") == digest(OUT / old["log"])):
            records.append(old)
            print(f"[{number}/{len(ordered)}] Resuming checked {name}", flush=True)
            save_progress("rebuilding")
            continue
        print(f"[{number}/{len(ordered)}] Checking {name}", flush=True)
        records.append({"module": name, **run(command, OUT / f"build-{name}.log", args.module_timeout),
                        "source_sha256": digest(source), "artifact_sha256": digest(target)})
        save_progress("rebuilding")
    save_progress("auditing")
    audit_log = OUT / "axioms.log"
    records.append(run([lean_binary, "-j1", *OWN_FLAGS, "AuditAll.lean"], audit_log, args.module_timeout))
    audited = {}
    count = None
    for line in audit_log.read_text().splitlines():
        if line.startswith("AXIOM_AUDIT "):
            entry = json.loads(line.removeprefix("AXIOM_AUDIT "))
            if set(entry["axioms"]) - ALLOWED_AXIOMS: raise RuntimeError(f"Unapproved dependency: {entry}")
            audited[entry["name"]] = entry
        elif line.startswith("AXIOM_AUDIT_COUNT "):
            count = int(line.removeprefix("AXIOM_AUDIT_COUNT "))
    if count is None or count != len(audited) or not audited:
        raise RuntimeError("Incomplete or duplicate axiom audit")
    claims = json.loads((ROOT / "CLAIMS.json").read_text())
    for claim in claims:
        for name in claim["declarations"]:
            if name not in audited: raise RuntimeError(f"Claim missing from imported axiom audit: {name}")
    print("Replaying the complete imported environment in the Lean kernel.", flush=True)
    save_progress("kernel_replay")
    records.append(run([checker_binary, "--fresh", "-v", "EntropyFluctuation"],
                       OUT / "kernel-replay.log", args.kernel_timeout))
    for item in owned:
        if digest(ROOT / item["source"]) != item["sha256"]:
            raise RuntimeError(f"Source changed during verification: {item['source']}")
    if release_sources() != frozen_sources:
        raise RuntimeError("Release source or verification configuration changed during verification")
    if pinned_dependencies() != dependencies:
        raise RuntimeError("A pinned dependency changed during verification")
    toolchain = subprocess.check_output([lean_binary, "--version"], cwd=ROOT, text=True).strip()
    evidence = {"verified_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                "lean": toolchain, "mathlib_revision": head, "pinned_dependencies": dependencies,
                "owned_sources": owned, "imported_module_count": len(ordered),
                "release_sources": frozen_sources,
                "ordinary_lake_build": {"receipt": lake_receipt_path.name,
                                        "sha256": digest(lake_receipt_path),
                                        "verified_at_utc": lake_receipt["verified_at_utc"]},
                "builds": records, "allowed_axioms": sorted(ALLOWED_AXIOMS),
                "audited_declarations": sorted(audited.values(), key=lambda row: row["name"]),
                "claims": claims, "status": "passed"}
    (OUT / "verification.json").write_text(json.dumps(evidence, indent=2)+"\n")
    checkpoint.unlink(missing_ok=True)
    print(f"PASS: {len(owned)} proof modules rebuilt; {len(audited)} declarations recursively audited.", flush=True)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, lambda *_: sys.exit(143))
    try: main()
    except (RuntimeError, ValueError, subprocess.SubprocessError) as error:
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT / "failure.json").write_text(json.dumps({
            "status": "failed", "error": str(error),
            "at_utc": dt.datetime.now(dt.timezone.utc).isoformat()}, indent=2)+"\n")
        print(f"VERIFICATION FAILED: {error}", file=sys.stderr)
        sys.exit(1)
