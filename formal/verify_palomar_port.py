#!/usr/bin/env python3
"""Verify this new source edition without replacing historical certXiv receipts.

The hosted full Palomar workflow remains a separate mandatory gate. This
script checks the complete source inventory, exact dependencies, real Lean
elaboration, actual recursive axioms, and fresh kernel replay. It never
treats a text search or an earlier-toolchain receipt as proof verification.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

from verify_evidence import imports, strip_comments

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent
OUT = REPO / "results" / "palomar-port"
BASELINE = REPO / "publication/palomar-port/source-baseline.json"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
CHALLENGE = "ConditionalFluctuationsChallenge"
SOLUTION = "ConditionalFluctuationsSolution"
UMBRELLA = "ConditionalFluctuationsPort"
AUDIT = "ConditionalFluctuationsAudit"
RAW_AUDIT = "ConditionalFluctuationsRawAudit"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def sources() -> list[Path]:
    return sorted(p for p in REPO.rglob("*.lean")
                  if ".lake" not in p.relative_to(REPO).parts
                  and ".git" not in p.relative_to(REPO).parts)


def input_hashes() -> dict[str, str]:
    paths = set(sources())
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if ".lake" in rel.parts or "__pycache__" in rel.parts:
            continue
        if path.is_file() and (path.suffix in {".py", ".toml", ".json", ".yaml", ".md", ".patch"}
                               or path.name in {"lean-toolchain", "LICENSE"}):
            paths.add(path)
    paths.update([BASELINE, REPO / "LICENSE", REPO / "NOTICE.md", REPO / ".gitignore",
                  REPO / "publication/palomar-port/compatibility-changes.json",
                  REPO / ".github/workflows/palomar-port.yml", REPO / ".github/workflows/verify.yml"])
    return {str(p.relative_to(REPO)): sha(p) for p in sorted(paths)}


def undo_module_migration(text: str) -> str:
    prefix = "module\n\n"
    if not text.startswith(prefix):
        raise ValueError("Missing migration module header")
    text = text[len(prefix):]
    text = text.removeprefix("-- Modified for the Palomar Lean 4.35.0 port; see PALOMAR_PORT_NOTES.md in the QICLean package.\n")
    text = text.replace("\n@[expose] public section\n", "", 1)
    suffix = "\nend -- Palomar public export section\n"
    if not text.endswith(suffix):
        raise ValueError("Missing migration export-section end")
    text = text[:-len(suffix)]
    return re.sub(r"(?m)^public import ", "import ", text)


def structure() -> dict:
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Unexpected project toolchain")
    if (ROOT / "vendor/QICLean/lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Unexpected vendor toolchain")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    git_entries = [p for p in manifest["packages"] if p["type"] == "git"]
    if next(p for p in git_entries if p["name"] == "mathlib")["rev"] != MATHLIB:
        raise ValueError("Unexpected Mathlib pin")
    for item in git_entries:
        if not re.fullmatch(r"[0-9a-f]{40}", item["rev"]):
            raise ValueError("Dependency is not immutably pinned")
        if not re.fullmatch(r"https://github\.com/[^/@]+/[^/@]+", item["url"]):
            raise ValueError("Unexpected dependency URL")
    for config in [ROOT / "lakefile.toml", ROOT / "vendor/QICLean/lakefile.toml"]:
        require = tomllib.loads(config.read_text())["require"]
        if next(p for p in require if p["name"] == "mathlib")["rev"] != MATHLIB:
            raise ValueError("Lakefile Mathlib pin differs")
    all_sources = sources()
    for p in all_sources:
        text = p.read_text()
        if len(text.splitlines()) > 10000 or not re.match(r"\s*module\b", strip_comments(text)):
            raise ValueError(f"Invalid regular Lean source structure: {p}")
        if p.stem != CHALLENGE:
            bad = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", strip_comments(text, strings=True))
            if bad:
                raise ValueError(f"Forbidden proof token in {p}: {bad}")
    challenge = ROOT / f"{CHALLENGE}.lean"
    if len(challenge.read_bytes()) > 100 * 1024 or len(challenge.read_text().splitlines()) > 1000:
        raise ValueError("Challenge exceeds the independent-statement size cap")
    if not imports(challenge) or any(not n.startswith("Mathlib.") for n in imports(challenge)):
        raise ValueError("Challenge directly imports non-Mathlib source")
    if CHALLENGE in imports(ROOT / f"{SOLUTION}.lean"):
        raise ValueError("Solution circularly imports Challenge")
    baseline = json.loads(BASELINE.read_text())
    adjustments = json.loads((REPO / "publication/palomar-port/compatibility-changes.json").read_text())
    adjusted = {r["path"]: r for r in adjustments}
    for item in baseline["files"]:
        p = REPO / item["path"]
        normalized = hashlib.sha256(undo_module_migration(p.read_text()).encode()).hexdigest()
        expected = adjusted.get(item["path"], {}).get("normalized_sha256", item["sha256"])
        if normalized != expected:
            raise ValueError(f"Unrecorded body change in {item['path']}")
    expected_paths = {r["path"] for r in baseline["files"]} | {
        f"formal/{n}.lean" for n in [CHALLENGE, SOLUTION, UMBRELLA, AUDIT, RAW_AUDIT]}
    if {str(p.relative_to(REPO)) for p in all_sources} != expected_paths:
        raise ValueError("Unexpected or missing substantive Lean file")
    config = json.loads((ROOT / "comparator.json").read_text())
    if config["challenge_module"] != CHALLENGE or config["solution_module"] != SOLUTION:
        raise ValueError("Comparator modules differ")
    if len(config["theorem_names"]) != 6 or set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("Unexpected selected theorem/axiom contract")
    # Comparator definition_names are replaceable definition holes. The matrix,
    # marginal, width and coefficient definitions are fixed statement content;
    # leaving this list empty requires exact transitive dependency comparison.
    if config.get("definition_names", []) != []:
        raise ValueError("Fixed matrix definitions must not be Comparator holes")
    # Exhaustive local source closure: the proof umbrella imports every original
    # proof source. Audit scripts and the independent Challenge are intentionally
    # separate elaboration targets, never premises of the Solution.
    by_module = {}
    for p in all_sources:
        base = ROOT / "vendor/QICLean" if "vendor" in p.relative_to(ROOT).parts else ROOT
        name = ".".join(p.relative_to(base).with_suffix("").parts)
        if name in by_module:
            raise ValueError(f"Duplicate local module {name}")
        by_module[name] = p
    seen = set()
    def visit(name: str) -> None:
        if name in seen or name not in by_module:
            return
        seen.add(name)
        for dep in imports(by_module[name]):
            visit(dep)
    visit(UMBRELLA)
    omitted = sorted(set(by_module) - seen - {CHALLENGE, AUDIT, RAW_AUDIT, "AuditAll"})
    if omitted or CHALLENGE in seen:
        raise ValueError(f"Wrong proof closure: omitted={omitted}; Challenge imported={CHALLENGE in seen}")
    return {"regular_lean_files": len(all_sources), "historical_lean_files": len(baseline["files"]),
            "proof_closure_modules": len(seen), "body_compatibility_changes": adjustments,
            "challenge_imports": imports(challenge), "selected_theorems": config["theorem_names"],
            "local_structure_only": True,
            "remaining_official_gate": "recursive authenticated Challenge provenance and full pinned Palomar workflow"}


def dependencies() -> dict:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    records = {}
    for item in manifest["packages"]:
        if item["type"] != "git":
            continue
        checkout = ROOT / manifest["packagesDir"] / item["name"]
        actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        dirty = subprocess.check_output(["git", "-C", str(checkout), "status", "--porcelain"], text=True).strip()
        if actual != item["rev"] or dirty:
            raise ValueError(f"Dirty or unpinned dependency {item['name']}")
        records[item["name"]] = {"revision": actual, "url": item["url"], "tracked_clean": True}
    if (ROOT / ".lake/packages/mathlib/lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Canonical Mathlib toolchain differs")
    return records


def run(command: list[str], name: str, timeout: int = 7200) -> dict:
    log = OUT / name
    t0 = time.monotonic()
    with log.open("w") as out:
        result = subprocess.run(command, cwd=ROOT, stdout=out, stderr=subprocess.STDOUT,
                                timeout=timeout, check=False)
    record = {"command": command, "exit_code": result.returncode,
              "seconds": round(time.monotonic() - t0, 3), "log": name, "log_sha256": sha(log)}
    if result.returncode:
        write_json(OUT / "failed-command.json", record)
        raise RuntimeError(f"Command exited {result.returncode}; see {log}")
    return record


def audit_records(exported_text: str, raw_text: str, ordered: list[str],
                  required_names: list[str]) -> tuple[list[dict], list[dict], dict]:
    """Retain module occurrences while validating the merged declaration inventory.

    Lean 4.35 Environment.subsumesInfo permits compatible generated theorems
    with the same name in different modules. Their module provenance remains
    separate here; the unchanged private-body audit binds each occurrence.
    """
    raw_lines = raw_text.splitlines()
    raw_roots = [json.loads(line.removeprefix("RAW_ROOTS "))
                 for line in raw_lines if line.startswith("RAW_ROOTS ")]
    raw_summaries = [json.loads(line.removeprefix("RAW_SUMMARY "))
                     for line in raw_lines if line.startswith("RAW_SUMMARY ")]
    if len(raw_summaries) != 1 or raw_lines.count("RAW_AXIOM_AUDIT_PASSED") != 1:
        raise ValueError("Incomplete raw-body axiom audit")
    raw_summary = raw_summaries[0]
    if (len(set(ordered)) != len(ordered)
            or len(raw_roots) != len(ordered)
            or len({row["module"] for row in raw_roots}) != len(raw_roots)
            or {row["module"] for row in raw_roots} != set(ordered)
            or len(raw_summary["modules"]) != len(ordered)
            or set(raw_summary["modules"]) != set(ordered)
            or set(raw_summary["reachable_axioms"]) - ALLOWED):
        raise ValueError("Raw-body module or axiom scope differs")
    for row in raw_roots:
        if len(row["names"]) != len(set(row["names"])):
            raise ValueError(f"Duplicate raw-body occurrence in module {row['module']}")
    raw_names = {name for row in raw_roots for name in row["names"]}
    if (len(raw_names) != raw_summary["root_declarations"]
            or any(name not in raw_names for name in required_names)):
        raise ValueError("Raw-body roots omit a selected or historical declaration")
    raw_by_module = {row["module"]: set(row["names"]) for row in raw_roots}

    declarations, occurrences, seen_pairs = {}, [], set()
    counts, module_counts = [], []
    for line in exported_text.splitlines():
        if line.startswith("PORT_AXIOM_AUDIT "):
            item = json.loads(line.removeprefix("PORT_AXIOM_AUDIT "))
            if (set(item) != {"module", "name", "kind", "type", "axioms"}
                    or any(not isinstance(item[key], str) or not item[key]
                           for key in ["module", "name", "kind", "type"])
                    or item["kind"] not in {"theorem", "declaration"}
                    or not isinstance(item["axioms"], list)
                    or any(not isinstance(name, str) for name in item["axioms"])
                    or set(item["axioms"]) - ALLOWED):
                raise ValueError("Invalid actual axiom row")
            pair = (item["module"], item["name"])
            if pair in seen_pairs:
                raise ValueError(f"Duplicate actual axiom occurrence {pair}")
            if (item["module"] not in raw_by_module
                    or item["name"] not in raw_by_module[item["module"]]):
                raise ValueError(f"Exported occurrence absent from its module's raw roots: {pair}")
            seen_pairs.add(pair)
            fields = {key: value for key, value in item.items() if key != "module"}
            previous = declarations.get(item["name"])
            if previous is not None:
                if (fields["kind"] != "theorem"
                        or fields != {key: value for key, value in previous.items() if key != "modules"}):
                    raise ValueError(f"Conflicting or non-theorem repeated declaration {item['name']}")
                previous["modules"].append(item["module"])
            else:
                declarations[item["name"]] = {**fields, "modules": [item["module"]]}
            occurrences.append(item)
        elif line.startswith("PORT_AXIOM_AUDIT_COUNT "):
            counts.append(int(line.removeprefix("PORT_AXIOM_AUDIT_COUNT ")))
        elif line.startswith("PORT_MODULE_COUNT "):
            module_counts.append(int(line.removeprefix("PORT_MODULE_COUNT ")))
        elif line.startswith(("PORT_AXIOM_AUDIT_COUNT", "PORT_MODULE_COUNT")):
            raise ValueError("Malformed actual axiom audit count footer")
    if not occurrences or counts != [len(occurrences)] or module_counts != [len(ordered)]:
        raise ValueError("Incomplete actual axiom audit occurrence/module counts")
    if any(name not in declarations for name in required_names):
        raise ValueError("Missing selected or historical claim declaration")
    for item in declarations.values():
        item["modules"].sort()
    return sorted(declarations.values(), key=lambda item: item["name"]), occurrences, raw_summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["structure", "mathlib-roots", "verify"])
    args = parser.parse_args()
    if args.mode == "mathlib-roots":
        print("\n".join(sorted({n for p in sources() for n in imports(p) if n.startswith("Mathlib.")})))
        return
    if args.mode == "structure":
        print(json.dumps(structure(), indent=2))
        return
    # Archive the entire previous attempt before even structural validation.
    # A failed preflight must not leave a stale pass at the current result path.
    if OUT.exists() and any(OUT.iterdir()):
        archive = OUT.parent / "palomar-port-attempts" / dt.datetime.now(dt.timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
        archive.parent.mkdir(parents=True, exist_ok=True)
        OUT.rename(archive)
    OUT.mkdir(parents=True, exist_ok=True)
    report = structure()
    frozen = input_hashes()
    pins = dependencies()
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    t0 = time.monotonic()
    stages = []
    def progress(phase: str) -> None:
        write_json(OUT / "progress.json", {"phase": phase, "started_at_utc": started,
                   "inputs": frozen, "dependencies": pins, "stages": stages})
    progress("building")
    # Serialized individual project targets avoid multiplying the substantial
    # matrix elaboration footprint. Lake still uses the ordinary target rules.
    by_module = {}
    for p in sources():
        base = ROOT / "vendor/QICLean" if "vendor" in p.relative_to(ROOT).parts else ROOT
        by_module[".".join(p.relative_to(base).with_suffix("").parts)] = p
    ordered, seen = [], set()
    def visit(name: str) -> None:
        if name in seen or name not in by_module: return
        seen.add(name)
        for dep in imports(by_module[name]): visit(dep)
        ordered.append(name)
    visit(UMBRELLA)
    for number, name in enumerate(ordered, 1):
        print(f"[{number}/{len(ordered)}] Lake build {name}", flush=True)
        stages.append(run(["lake", "build", name], f"build-{name}.log"))
        progress("building")
    stages.append(run(["lake", "build", CHALLENGE], "build-challenge.log"))
    stages.append(run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "AuditAll.lean"], "historical-audit.log"))
    stages.append(run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", f"{AUDIT}.lean"], "all-source-axioms.log"))
    stages.append(run(["lake", "env", "lean", "-j1", "-DautoImplicit=false",
                       "-DwarningAsError=true", "--run", f"{RAW_AUDIT}.lean"],
                      "raw-body-axioms.log"))
    progress("audits-complete")
    selected = json.loads((ROOT / "comparator.json").read_text())["theorem_names"]
    historical = [name for group in json.loads((ROOT / "CLAIMS.json").read_text()) for name in group["declarations"]]
    declarations, occurrences, raw_summary = audit_records(
        (OUT / "all-source-axioms.log").read_text(), (OUT / "raw-body-axioms.log").read_text(),
        ordered, selected + historical)
    write_json(OUT / "audited-declarations.json", declarations)
    write_json(OUT / "audited-occurrences.json", occurrences)
    objects = {str(p.relative_to(ROOT)): sha(p) for base in
               [ROOT / ".lake/build/lib/lean", ROOT / "vendor/QICLean/.lake/build/lib/lean"]
               for p in sorted(base.rglob("*.olean*")) if p.is_file()}
    progress("fresh-kernel")
    stages.append(run(["lake", "env", "leanchecker", "--fresh", "-v", UMBRELLA], "fresh-kernel.log"))
    if frozen != input_hashes() or pins != dependencies():
        raise ValueError("Source or dependencies changed during verification")
    if any(sha(ROOT / p) != digest for p, digest in objects.items()):
        raise ValueError("Proof object changed during fresh replay")
    lean = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=ROOT, text=True).strip()
    record = {"status": "passed", "verified_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "started_at_utc": started, "seconds": round(time.monotonic() - t0, 3),
              "lean": lean, "structure": report, "inputs": frozen, "dependencies": pins,
              "stages": stages, "audited_declaration_count": len(declarations),
              "audited_occurrence_count": len(occurrences), "selected_theorems": selected,
              "historical_claim_declaration_count": len(historical), "objects_before_after_fresh": objects,
              "raw_body_audit": raw_summary,
              "official_full_palomar_preflight": "separate mandatory gate; not certified by this script"}
    write_json(OUT / "verification.json", record)
    print(f"PASS: {len(ordered)} substantive modules; {len(declarations)} unique audited declarations; "
          f"{len(occurrences)} module occurrences; fresh replay", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, RuntimeError, subprocess.SubprocessError, OSError) as error:
        if len(sys.argv) > 1 and sys.argv[1] == "verify":
            (OUT / "verification.json").unlink(missing_ok=True)
            write_json(OUT / "failure.json", {"status": "failed", "at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                                             "error": str(error)})
        raise
