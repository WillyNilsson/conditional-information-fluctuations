# First hosted port attempt and bounded lint repair

The first hosted candidate was public commit
`a4756e4d3da2f357e6e02f7db2176482b4c12328`, tree
`4c0f560806ef039207a4136644ebc8adfa374da6`. Both source jobs compiled
103 of the 113 proof modules, including `GaussianCoupling` and
`CanonicalGaussian`, before the same Lean 4.35 linter failure in module 104,
`EntropyFluctuation.SharpnessLimits`.

| Event | Source verification | Official Palomar workflow |
|---|---|---|
| Push | [49448033323](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49448033323), failed | [49448033909](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49448033909), failed |
| Pull request | [49448037511](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49448037511), failed | [49448038087](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49448038087), failed |

The exact diagnostic is at `SharpnessLimits.lean:38:15`: the unused-tactic
linter requires `<;>` to be replaced with `;` or removed. The successor makes
the one-line change `field_simp <;> ring` to `field_simp; ring` inside the
existing `all_goals` block and records its normalized source hash in
`compatibility-changes.json`. It changes no theorem statement, hypothesis,
definition, toolchain pin, warning option, linter option, or workflow.

Both official mechanical reports have `status: fail` and
`stage: solution-build`, quoting that same diagnostic. They recorded the
canonical Challenge's provenance with `trust_level: high` and no untrusted
sources, with `definition_names: []`. Neither report reached a Comparator
or additional-kernel pass. The source jobs did not reach their historical,
exported, or raw declaration audits or fresh `leanchecker` replay. The
numerical jobs passed separately; numerical checks certify no theorem.

## Evidence and successor state

The four ZIP files here are the original GitHub artifacts from both source
jobs and both official jobs. Their bytes are unchanged.
`artifacts.json` records each run, job, artifact, exact head, GitHub ZIP
digest, and every extracted member's digest. Downloaded ZIP hashes were
checked against GitHub's recorded digests. Each source `progress.json`
matches the original 142-input freeze, all 103 success-log hashes match,
and its current `verification.json` is absent. These are failed attempts,
preserved as such.

`source-freeze.json` freezes the corrected source. Its only input changes
are the one proof file and its compatibility-manifest entry.
`structure.json` is a pure source-structure check; it is not a Lean build.
`review.json` separates the observed old-candidate results from the
unverified corrected source. `publishing-hygiene.json` records the focused
exclusion of private status links and signed credentials in this packet.

The earlier `recovered-2026-12-15/source-freeze.json` and all prior receipts
remain unchanged. No heavy local Lean attempt was started for this fix.
The corrected source still needs complete hosted source compilation, all
three audits, fresh replay, and the pinned official Palomar workflow.
The pull request remains a draft and venue intake remains blocked.

The port descends from historical public commit
`48c7d9b547d6457355599e21167b38c0153d98e4`; it remains a separate Lean 4.35
edition. Editorial main commit
`6e5b2f65884d942e1e48b3acfcfffb5bbe7c61b9` has not been merged into this
source. Reconcile versioned historical entrypoints before considering a
merge, even if the hosted technical gates later pass.

ChatGPT prepared the source repair and receipt checks. A separate AI
integration worker reviewed the surrounding tactic change without running
Lean. Hosted rebuilding is the deciding validation. No independent human
expert review is asserted.
