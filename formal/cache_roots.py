#!/usr/bin/env python3
"""List the actual direct Mathlib imports for upstream cache acquisition."""
from pathlib import Path
from verify_evidence import imports

root = Path(__file__).resolve().parent
sources = [*(root / "EntropyFluctuation").glob("*.lean"),
           *(root / "vendor/QICLean/QICLean").rglob("*.lean")]
for name in sorted({name for source in sources for name in imports(source)
                    if name.startswith("Mathlib.")}):
    print(name)
