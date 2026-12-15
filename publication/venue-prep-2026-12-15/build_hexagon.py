#!/usr/bin/env python3
"""Build the source-preserving Hexagon candidate with actual pdfLaTeX.

Run with a normally configured TeX Live installation. --local-tex-format-dir
supports the existing scratch format/search setup in this execution environment;
it is never included in the submission source archive.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import zipfile


ROOT = Path(__file__).resolve().parents[2]
PREP = Path(__file__).resolve().parent
TARGET = PREP / "hexagon"
BASE_COMMIT = "48c7d9b547d6457355599e21167b38c0153d98e4"
SOURCE_TEX_SHA256 = "537ae649c333bec38a50ea8ecc65cd0d2ca2365a2a980378fcb760b7d62ad0dc"
BIB_SHA256 = "60cb4ce892c9b6c2b07b4ea4334ef3fc63ea07fec50c3a62a4d761f159396076"


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--local-tex-format-dir", type=Path)
    args = parser.parse_args()
    TARGET.mkdir(parents=True, exist_ok=True)
    evidence = PREP / "evidence"
    evidence.mkdir(exist_ok=True)

    original_bytes = (ROOT / "publication/manuscript_source.tex").read_bytes()
    bibliography = (ROOT / "REFERENCES.bib").read_bytes()
    assert sha256(original_bytes) == SOURCE_TEX_SHA256, "Frozen source changed"
    assert sha256(bibliography) == BIB_SHA256, "Frozen bibliography changed"
    original = original_bytes.decode()
    old_author = "\\author{Willy Nilsson, research direction; ChatGPT, mathematics and\nwriting}"
    old_metadata = "pdfauthor={Willy Nilsson, research direction; ChatGPT, mathematics and writing},"
    assert original.count(old_author) == original.count(old_metadata) == 1
    prepared = original.replace(old_author, "\\author{Willy Nilsson\\\\Independent researcher}", 1)
    prepared = prepared.replace(old_metadata, "pdfauthor={Willy Nilsson},", 1)
    delimiter = "\\begin{document}"
    assert original.split(delimiter, 1)[1] == prepared.split(delimiter, 1)[1]
    (TARGET / "paper.tex").write_text(prepared)
    (TARGET / "REFERENCES.bib").write_bytes(bibliography)

    env = os.environ.copy()
    local_runtime = None
    if args.local_tex_format_dir:
        local_runtime = args.local_tex_format_dir.resolve()
        assert (local_runtime / "pdflatex.fmt").is_file()
        assert (local_runtime / "pdftex.map").is_file()
        roots = [Path("/usr/share/texlive/texmf-dist"), Path("/usr/share/texmf")]
        env["TEXFORMATS"] = str(local_runtime) + ":"
        env["TEXINPUTS"] = ".:" + ":".join(str(p / "tex") + "//" for p in roots) + ":"
        for key, subdir in [("TFMFONTS", "tfm"), ("VFFONTS", "vf"),
                            ("T1FONTS", "type1"), ("ENCFONTS", "enc")]:
            env[key] = ":".join(str(p / "fonts" / subdir) + "//" for p in roots) + ":"
        env["TEXFONTMAPS"] = str(local_runtime) + ":" + ":".join(
            str(p / "fonts/map") + "//" for p in roots) + ":"

    command = ["pdflatex", "-halt-on-error", "-interaction=nonstopmode", "-no-shell-escape", "paper.tex"]
    runs = []
    for pass_number in (1, 2):
        result = subprocess.run(command, cwd=TARGET, env=env, text=True, capture_output=True)
        log = evidence / f"pdflatex-pass-{pass_number}.txt"
        log.write_text(result.stdout + result.stderr)
        runs.append({"command": command, "pass": pass_number, "exit_code": result.returncode,
                     "log": str(log.relative_to(PREP)), "log_sha256": sha256(log.read_bytes())})
        if result.returncode:
            raise RuntimeError(f"pdfLaTeX pass {pass_number} failed; inspect {log}")

    font_result = subprocess.run(["pdffonts", "paper.pdf"], cwd=TARGET, text=True,
                                 capture_output=True, check=True)
    (evidence / "pdf-fonts.txt").write_text(font_result.stdout)
    info_result = subprocess.run(["pdfinfo", "paper.pdf"], cwd=TARGET, text=True,
                                 capture_output=True, check=True)
    (evidence / "pdf-info.txt").write_text(info_result.stdout)
    last_log = (TARGET / "paper.log").read_text(errors="replace")
    warning_lines = [line for line in last_log.splitlines()
                     if any(x in line for x in ["Warning:", "Overfull", "Missing character:"])]

    archive = TARGET / "conditional-information-fluctuations-hexagon-source.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED) as z:
        for name in ("paper.tex", "REFERENCES.bib"):
            item = zipfile.ZipInfo(name, date_time=(2026, 12, 15, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o644 << 16
            z.writestr(item, (TARGET / name).read_bytes())
    with zipfile.ZipFile(archive) as z:
        assert z.namelist() == ["paper.tex", "REFERENCES.bib"]
        assert z.read("paper.tex") == (TARGET / "paper.tex").read_bytes()

    pages = re.search(r"^Pages:\s+(\d+)", info_result.stdout, re.M)
    receipt = {
        "preserved_proof_source_commit": BASE_COMMIT,
        "edition": "Editorial revision, 15 December 2026; no new certXiv version deposited",
        "prior_publication": "https://certxiv.org/abs/certxiv:2612.00093v1",
        "original_generated_tex_sha256": SOURCE_TEX_SHA256,
        "bibliography_sha256": BIB_SHA256,
        "changes": ["Human-only author and PDF-author metadata for this venue package; current reviewed editorial body and AI contribution credit retained verbatim. Relative to certXiv v1, the manuscript has the separately documented editorial corrections; proof sources and mathematical results are unchanged."],
        "document_body_identical_to_current_generated_editorial_source": True,
        "engine": subprocess.check_output(["pdflatex", "--version"], text=True).splitlines()[0],
        "local_format_recovery_used": local_runtime is not None,
        "commands": runs,
        "pages": int(pages.group(1)) if pages else None,
        "final_warning_lines": warning_lines,
        "submission_archive_members": ["paper.tex", "REFERENCES.bib"],
        "lean_attachments_in_submission_archive": False,
        "outputs_sha256": {name: sha256((TARGET / name).read_bytes())
                           for name in ["paper.tex", "REFERENCES.bib", "paper.pdf", archive.name]},
        "external_submission_performed": False,
    }
    (PREP / "hexagon-build.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"pages": receipt["pages"], "warnings": warning_lines,
                      "archive": str(archive), "scientific_body_identical": True}))


if __name__ == "__main__":
    main()
