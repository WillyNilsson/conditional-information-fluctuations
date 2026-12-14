#!/usr/bin/env python3
"""Build the complete paper and a citation-keyed source for submission.

MANUSCRIPT.md remains the readable canonical source. Its numeric references
are converted to the matching BibTeX keys before Pandoc typesets the paper.
This also gives automated reference checkers explicit citation identities.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "publication"
KEYS = {
    1: "LiebRuskai1973", 2: "Ruskai2002", 3: "BertaSeshadreesanWilde2015",
    4: "NussbaumSzkola2009", 5: "VanErvenEtAl2015", 6: "SasonVerdu2016",
    7: "HaydenJozsaPetzWinter2004", 8: "OpenAIAreaLaw2026",
    9: "PicardQueyranne1980", 10: "CompanionNetwork2026", 11: "ChristandlEtAl2024",
    12: "ThermalCompanion2026",
}


def main() -> None:
    OUT.mkdir(exist_ok=True)
    source = (ROOT / "MANUSCRIPT.md").read_text().split("# References", 1)[0]
    used = set()

    def citation(match):
        numbers = [int(x.strip()) for x in match[1].split(",")]
        used.update(numbers)
        entries = ["@"+KEYS[n] for n in numbers]
        if match[2]:
            entries[-1] += ", "+match[2]
        return "["+"; ".join(entries)+"]"

    source = re.sub(r"\[([0-9]+(?:,\s*[0-9]+)*)(?:, ([^\]]+))?\]", citation, source)
    if used != set(KEYS):
        raise RuntimeError(f"Citation map does not cover the exact bibliography: {used}")
    source = source.replace("geometry: margin=25mm", "bibliography: REFERENCES.bib\ncsl: publication/ieee.csl\ngeometry: margin=25mm")
    source += "# References\n"
    (OUT / "manuscript_source.md").write_text(source)
    common = ["pandoc", "publication/manuscript_source.md", "--standalone", "--citeproc",
              "--from", "markdown+tex_math_dollars", "-V", "mainfont=DejaVu Serif",
              "-V", "sansfont=DejaVu Sans", "-V", "monofont=DejaVu Sans Mono"]
    subprocess.run(common+["--to", "latex", "-o", "publication/manuscript_source.tex"], cwd=ROOT, check=True)
    subprocess.run(common+["--pdf-engine=tectonic", "-o", "publication/conditional_information_fluctuations.pdf"], cwd=ROOT, check=True)
    files = [ROOT / "MANUSCRIPT.md", ROOT / "REFERENCES.bib", OUT / "ieee.csl",
             OUT / "manuscript_source.md", OUT / "manuscript_source.tex",
             OUT / "conditional_information_fluctuations.pdf"]
    receipt = {"sources_and_outputs": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                      for p in files},
               "pandoc": subprocess.check_output(["pandoc", "--version"], text=True).splitlines()[0],
               "tectonic": subprocess.check_output(["tectonic", "--version"], text=True).strip()}
    (OUT / "paper-build.json").write_text(json.dumps(receipt, indent=2)+"\n")
    print("Built complete PDF and matching citation-keyed sources.")


if __name__ == "__main__":
    main()
