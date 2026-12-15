# Fifth hosted attempt and generated-theorem occurrence repair

At public `ed1dc6cb3a68b6c39ecc86f334bd9d2bf80ece49`, tree
`079a0a771e546f6ea5361d84e7ffcbb1f324ab1d`, the official preflight passed
again. The complete-source job compiled all 113 proof modules, built the
independent Challenge, and completed the historical, exported, and raw
audit commands. Its Python report parser then rejected compatible
generated theorem names that occurred in multiple modules. Fresh kernel
replay was not reached, so this remains a failed complete-source run.

| Gate | Actual result at `ed1dc6c` |
| --- | --- |
| [Source run 49457786801](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49457786801) | Failed in Python exported-row validation after all three audit commands. |
| Proof builds and Challenge | All 113 proof-module log hashes verified; independent Challenge build completed. |
| Historical audit | 950 distinct rows, including all 61 historical claims; only the three permitted axioms. |
| Exported audit command | Completed with 2,017 occurrence rows and 2,005 distinct names. Nine theorem names recur across modules, contributing 12 extra occurrences. No disallowed axiom row. |
| Raw audit | Passed over all 113 modules: 2,503 distinct roots and 70,007 reachable declarations; only `Classical.choice`, `Quot.sound`, and `propext`; no unsafe or partial declarations. |
| Fresh replay | Not reached. No `fresh-kernel.log` or final `verification.json`. |
| [Official run 49457787018](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49457787018) | Full pinned preflight passed for six selected theorems with `definition_names=[]`. Lean's default kernel accepted the solution; con-ron accepted 60,952 declarations with `--verified`; NanoDa accepted. |
| Numerical diagnostics | Passed separately; the original numerical ZIP is also preserved and hash-bound. |

The mechanical report's warnings/errors arrays are empty and its
Challenge has no untrusted sources. Style/deprecation warnings in build
logs are a separate category. The pipeline remains pinned to
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, with Lean 4.35.0 and the
approved `palomar-standard-v1` execution profile. No venue intake occurred.

The source `progress.json` retains 113 build-stage records because the old
driver did not checkpoint the later audit stages before parsing their
output. Completion of those commands follows from the authenticated
driver's control flow and job traceback: it reached the parser only after
their `run()` calls returned. The complete exported footers and raw pass
marker are preserved, and no failed-command receipt exists. This packet
does not invent missing stage receipts or a fresh-replay result.

## Why module occurrences are distinct from declaration names

The pinned Lean 4.35 `Environment.subsumesInfo` implementation explicitly
permits compatible same-name generated theorems in different modules.
It checks names, types, universe parameters, and compatible theorem
metadata. The theorem proof values need not be identical. Import
finalization keeps the first module in `const2ModIdx` while it may replace
the merged declaration with a richer compatible entry. Selecting one
module as the sole origin would discard the other actual occurrences.

All nine repeated names in this run are generated `.eq_1` or `.congr_simp`
theorems. Their recorded kind, type text, and axiom arrays match exactly;
their module fields differ. All 2,017 `(module, name)` pairs are unique
and occur in that same module's unchanged raw-root inventory. The raw
inventory contains 2,515 occurrences and 2,503 distinct roots. Four of
the 113 modules legitimately contribute no exported rows, so complete
module coverage is bound through the raw inventory and the explicit
module-count footer.

## Bounded verifier correction

Only `formal/verify_palomar_port.py` changes among the 142 frozen inputs.
Its new pure `audit_records()` function preserves every exported
occurrence and creates a separate unique-declaration inventory whose
records list every contributing module. It rejects repeated `(module,
name)` pairs, repeated non-theorem declarations, conflicting audited
fields, disallowed axioms, missing required claims, and occurrences absent
from the corresponding raw module. It also rejects duplicate raw names
or module entries, incorrect or repeated count footers, malformed reserved
count prefixes, and incomplete raw-pass markers.

The output now includes both `audited-occurrences.json` and
`audited-declarations.json`; the final receipt records both counts. One
checkpoint after the audit commands records their completed stages before
report parsing, so a future parser failure retains that stage evidence.
The complete-module, raw-axiom, required-name, unchanged-input, unchanged
object, and fresh-replay gates remain in place.

The exact reviewed verifier has SHA256
`ed7e78ba57e89b9f396b10d317c521bbc3ffa6d689086f54710010c5d6c2b177`.
All Lean files, both audit helpers, mathematical definitions and proofs,
strict options, dependency pins, and workflows are byte-identical to
`ed1dc6c`. This correction does not turn that historical failed run into
a complete-source pass.

## Actual data checks and independent review

The original parser statements extracted from immutable `ed1dc6c`
reproduce the failure on its actual exported log. The final candidate
accepts the authenticated exported/raw logs and preserves exactly 2,005
distinct declarations and all 2,017 module occurrences, with the complete
module provenance of each declaration.

The initial candidate's report is preserved separately. After the
independent reviewer identified missing duplicate-raw and malformed-footer
rejections, the final bounded command passed one positive and 25 negative
cases in 0.773 seconds. Those cases cover forbidden axioms, conflicting
records, non-theorem repetition, duplicate pairs, missing claims and
module membership, incorrect or repeated counts, duplicate raw modules
and names, missing pass markers, and malformed footer prefixes.

`parser-fixtures.tar.gz` preserves the exact original, initial, and final
verifier sources, both fixture drivers, reports, logs, and command
bindings. Its 12 members are bound by `parser-fixtures.manifest.json`;
the archive SHA256 is
`276a6a51125b36fb6b1d5b57e178a78b4198ef7ed4982bfba1b8f1026c564d68`.
The fixture drivers deterministically derive corrupt inputs from the
preserved original logs and record every resulting input hash.

The independent AI reviewer authenticated the original archive and all
26 final owner cases, then ran eight independent pure-parser invocations:
one exact positive check and seven negative checks. The exact final
candidate passed that review. The reviewer receipts are copied verbatim
into `independent-review/`; the parent supervisor also read and approved
the production diff. These are data-parser checks and source review.
No local Lean invocation, project build, or fresh kernel replay was used
to validate this parser correction.

## Preserved evidence and remaining gates

All three original hosted ZIPs are preserved unchanged. `artifacts.json`
binds exact heads, runs, jobs, GitHub archive digests, and every member
digest. The complete decoded source-job log is preserved byte-for-byte in
gzip, including its original trailing spaces, with both compressed and
decoded hashes. `parser-diagnosis.json`, `review.json`, and the observation at
04:05:04 UTC on 15 December 2026 distinguish the completed audits from
the failed parser and unreached fresh replay. Earlier freezes, packets,
and observations remain unchanged.

`source-freeze.json` binds the successor's 142 inputs; only the verifier
script hash differs from the r4 freeze. The successor requires its own
exact-head complete-source workflow, fresh replay, and official preflight.
PR4 remains draft and intake is blocked until those gates pass. The
historical certXiv/Lean 4.33.1 entrypoints still need reconciliation with
the separate editorial main before merge.
