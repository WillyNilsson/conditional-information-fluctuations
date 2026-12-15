# Palomar Lean 4.35.0 source edition

This is a new compatibility edition of the existing vendored QICLean subset.
Its upstream source is still QICLean commit `f806e295e00dfeae30ab0c6610dbf9083333d3bc`;
`upstream-sources.json`, the original `PORT_NOTES.md`, and `compatibility.patch`
remain byte-preserved historical records of the earlier Lean 4.33.1 backport.
They are not verification receipts for this new toolchain.

Every vendored Lean source now declares `module`, exports its existing public
imports, and places declarations in an exposed public section. Original
copyright and Apache-2.0 notices remain intact. A prominent new notice is
added to each modified file. The package now pins Lean 4.35.0 and canonical
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Any additional compatibility repair is listed, with original and normalized
source hashes, in [`compatibility-changes.json`](../../../publication/palomar-port/compatibility-changes.json).
The actual source difference is reviewable in Git; no scientific assumption
or theorem conclusion is intentionally changed. Compilation and axiom/kernel
status belongs only to the new edition's exact-source receipts.

QICLean and its imported/adapted Mathlib proofs remain under their original
Apache-2.0 licenses. The repository's new CC-BY-4.0 source-edition license does
not replace these separately attributed licenses.
