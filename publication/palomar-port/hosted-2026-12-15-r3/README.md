# Third hosted attempt and coefficient bridge correction

Candidate `1acb2fe0648a4bc19de92ff6160c2732837d8adb`, tree
`dc1b9699dfbd5b0ffb81a1a4940d46fef71f2774`, cleared the earlier
`SharpnessLimits` failure. Both source jobs compiled 111/113 modules before
failing in `ConditionalFluctuationsSolution.coefficient_eq_source`.

| Event | Source verification | Official Palomar workflow |
|---|---|---|
| Push | [49451562825](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49451562825), failed | [49451563074](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49451563074), failed |
| Pull request | [49451571150](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49451571150), failed | [49451571404](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49451571404), failed |

The zero branch used `simp only [coefficient, ite_eq_left rfl, ...]`.
The simplifier changed the condition `0 = 0` to `True` before the
specialized conditional rewrite applied, leaving an unsolved if-True goal
and an unused-simp-argument error. Both official reports identify this
same Solution build failure. They contain no Comparator or
additional-kernel pass; the source jobs reached no audit or fresh replay.
The numerical jobs passed separately and certify no theorem.

## One-line correction and targeted check

The successor replaces `simp only` with `rw` in that zero branch, retaining
the same coefficient definition and existing proved rewrite lemmas. The
nonzero branch already uses `rw`. Inspection of the remaining Solution
adapter found no other instance of the failing simp-only/conditional-rule
pattern. All fourteen fixed definitions, theorem statements, hypotheses,
strict warning/linter options, pins, and workflows are unchanged. This
new adapter file is outside the historical source-normalization list;
the successor freeze records it as the only changed proof/configuration
input, and `review.json` records the exact proof-script replacement.

The targeted check extracted the actual coefficient definition and the
complete `coefficient_eq_source` bridge from the adapter. It used the
existing pinned `EntropyFluctuation.SharpScalar` import with Lean 4.35,
`linter.unusedSimpArgs`, `linter.unusedTactic`, and warnings treated as
errors. The original control reproduced both hosted errors (exit 1,
28.909 seconds). The corrected bridge passed both zero and nonzero cases
(exit 0, 3.284 seconds). `CoefficientBridge*.lean.txt`, their logs, and
`coefficient-bridge-check.json` preserve the exact inputs and outcomes.

That targeted result certifies this extracted bridge under its cached
imports. It is not a matrix-adapter build, all-source audit, fresh replay,
or official preflight pass. No project or dependency rebuild was started.

## Evidence and remaining gates

All four original failure ZIPs are preserved unchanged. `artifacts.json`
binds exact runs, head, GitHub archive digests, and every member digest.
Both source progress maps match the preceding 142-input freeze; all 222
successful compile-log hashes match; both current pass receipts are
absent. `observation.json` preserves the public-only observation at
03:12:09 UTC on 15 December 2026. All earlier packets remain unchanged.

`source-freeze.json` binds the corrected 142 inputs. `structure.json` is
only a source-inventory check. The new exact head still needs all 113
module builds, the independent Challenge, historical/exported/raw-body
axiom audits, fresh replay, and the full pinned official preflight. The
PR remains draft, intake remains blocked, and the historical certXiv/Lean
4.33.1 edition entrypoints still need reconciliation before merge.

ChatGPT prepared the repair and receipt checks; the parent supervisor
approved its bounded compatibility scope. The targeted Lean result is
reported separately from independent AI or human expert proof review.
