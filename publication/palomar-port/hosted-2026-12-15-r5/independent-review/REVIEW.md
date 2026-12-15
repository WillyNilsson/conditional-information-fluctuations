# Independent review of the conditional-port occurrence parser

**Decision: the exact final parser repair passes this bounded review and is suitable for hosted validation. A complete successor source gate and fresh replay remain required.**

Reviewed file: `formal/verify_palomar_port.py`. Final SHA256: `ed7e78ba57e89b9f396b10d317c521bbc3ffa6d689086f54710010c5d6c2b177`. The public base is `ed1dc6cb3a68b6c39ecc86f334bd9d2bf80ece49`. Only that Python verifier differs; both Lean audit helpers and all mathematical sources remain unchanged.

## Authenticated cause and actual outcome

The original source artifact contains 2,017 exported module/name occurrences representing 2,005 unique declaration names. Nine generated theorem names appear in several distinct modules, adding 12 occurrences. Every repeated theorem record agrees on its name, kind, printed statement and axioms. There are no disallowed exported axiom rows. The exact old parser, independently extracted from the public source and executed on the real log, rejects the second occurrence of `EntropyFluctuation.Quantum.centeredSelfInformation.eq_1`, in `EntropyFluctuation.ReindexGeometry` after its earlier occurrence in `EntropyFluctuation.InformationWidth`.

The pinned Lean 4.35 primary source is `/home/agent/.elan/toolchains/leanprover--lean4---v4.35.0/src/lean/Lean/Environment.lean`. The documentation immediately before `subsumesInfo`, beginning at line 2249, explains why generated equational theorems may occur in different files. The importer requires compatible names, types and universe parameters. This supports preserving repeated theorem occurrences; it does not justify silently discarding module provenance or allowing repeated non-theorems.

The exported Lean command completed and the unchanged raw-body log records a pass across 113 modules, 2,503 unique roots and 70,007 reachable declarations, with only the permitted three axioms. Nevertheless, the source workflow failed in Python postprocessing. No fresh-replay log or final verification-pass receipt exists in that artifact. The official six-target preflight passed separately for the same public head. These outcomes remain distinct.

## Final parser contract

The final parser preserves every exported occurrence, rejects duplicate `(module, name)` pairs, and requires each occurrence to appear in the raw-root list for that same module. It groups records by declaration name only after these checks. Cross-module repetition is allowed solely for theorem records with identical non-module fields, and every contributing module is retained in the grouped record.

It checks the complete raw module inventory and summary against all 113 expected build modules. Four modules legitimately contribute no exported rows, so nonempty exported rows are not required for every module. The occurrence footer must report all 2,017 occurrences; the separate unique declaration count is 2,005. Both count footers must be present exactly once and must match. All six selected targets and 61 historical claim names remain mandatory in the unique exported inventory and raw roots.

The permitted axioms stay `propext`, `Quot.sound`, and `Classical.choice`. The raw traversal and Lean project-axiom guard are unchanged. The verifier writes separate occurrence and grouped-declaration records, records the completed Lean audit command stages before parser validation, and retains its later fresh-replay and source/dependency/object identity gates before issuing a final pass.

## Review findings resolved

The first proposed parser converted raw names into sets before checking multiplicity. A bounded independent corruption test demonstrated that a duplicate raw `(module, name)` occurrence was accepted. The final parser rejects such duplicates before set construction and validates raw/summary module multiplicity.

The first proposal also ignored an extra malformed count-looking footer. The final parser rejects malformed reserved count prefixes, as well as repeated, absent and incorrect count footers. Both findings are resolved in the reviewed hash.

## Validation inspected and performed

The owner’s source-bound fixture report, driver, command, log and input hashes were checked. Its actual-data positive case preserves all 2,017 occurrences and grouped module provenance. All 25 corrupt-data cases reject, covering duplicate exported pairs, conflicting types/kinds/axioms, repeated non-theorems, forbidden axioms, unknown modules, absent same-module raw membership, count/footer errors, missing required declarations, incomplete raw inventories and pass markers, and the two review findings.

The reviewer independently performed eight pure-parser invocations: the real positive dataset and seven targeted corruptions. These confirm the raw-duplicate and malformed-footer repairs, rejection of a missing historical claim with a correctly recomputed occurrence count, rejection of substituting 2,005 for the occurrence footer, rejection of an unknown raw module, and rejection of a nonnumeric count. These tests overlap the owner’s cases and are not counted as a larger set of distinct corruption scenarios.

No Lean command, project build or fresh replay was run by the reviewer. No production or administrative files were edited. The diagnosis, precise input/report hashes, tests and scope limits are recorded in `diagnosis.json`, `final-parser-checks.json` and `review.json`. There is no remaining code-review blocker for this exact parser change; the next hosted execution must supply the remaining full-source/fresh evidence.
