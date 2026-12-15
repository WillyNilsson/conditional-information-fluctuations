# Conditional-information Palomar source edition

This isolated publication adapter preserves the result published as
[certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1) and historical
source [`48c7d9b547d6457355599e21167b38c0153d98e4`](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/48c7d9b547d6457355599e21167b38c0153d98e4).
It is a new Lean 4.35.0/module-system edition. It is not a resubmission to
certXiv, a Palomar registration, or a claim that the old receipts verify new
source bytes.

## Candidate status — draft, 15 December 2026

This edition is ready for source review and exact-commit hosted validation.
It is **not ready for Palomar intake**. The complete source structure contains
117 regular Lean files and an exhaustive 113-module proof closure. All 112
historical files remain present, with their migration and compatibility changes
bound to the recorded baseline. The independent Challenge previously elaborated
under Lean 4.35.0 with exit zero and exactly its six intentional statement-hole
warnings. Its source hash is unchanged; see
[the Challenge attempt record](local-challenge-attempts.json).

The recovered predecessor attempt had actually completed 86 proof modules,
beyond the older 65-module handoff. The continuation repaired the Gaussian
import and `HasLaw` API change and obtained an actual successful strict compile
of `EntropyFluctuation.GaussianCoupling`, bringing authenticated compilation
coverage to **87 of 113 modules**. Reuse is limited to successful commands with
matching source and recursive local-source closure, exact clean dependency
pins, compiler/flags, original log hashes and object hashes. This is
authenticated compilation reuse plus affected-source rebuilding; it is not a
fresh all-source build.

The next module, `EntropyFluctuation.CanonicalGaussian`, was terminated by
signal 9 with no compiler diagnostic. Monitored attempts showed substantial
file-page I/O, and interrupted attempts are preserved. The termination is not
reported as a Lean proof error, nor attributed conclusively to a particular
memory limit. The complete Solution build, exported-metadata and private-body
audits, fresh full-environment replay, actual Comparator result and official
full Palomar preflight **have not passed for this edition**. These remain
mandatory hosted gates. The [continuation record](recovered-2026-12-15/README.md)
contains the source changes, receipt boundaries, independent code review and
preserved failed/interrupted attempts.

| Gate | Evidence and scope |
| --- | --- |
| Historical published edition | Exact source and receipts remain in Git and `results/formal/`; certXiv v1 has its own TCB-0 replay |
| Current venue rules | [Independent policy review](policy-review/README.md), pinned to Policy `948d98a183daabdf3936c9524d3900ebe896d790` and Submission `e54accd4d2753bddebc7a485cad6f6ca73ec6df5` |
| Source inventory | [Structure check](structure-check.json): all 112 old Lean files migrate; 117 current regular Lean files; complete 113-module proof closure |
| Independent Challenge elaboration | Actual Lean 4.35.0 exit zero; intentional holes remain isolated from Solution |
| Mathematical adapter | [Dated statement review](semantic-review.json): six genuine matrix statements and fourteen explicit definitions; no compilation claim |
| Local compilation | 87/113 modules have authenticated successful compiler evidence; the next module was killed by signal 9; no complete local validation receipt exists |
| Raw audit implementation review | [Independent AI code review](recovered-2026-12-15/palomar-raw-audit-review.json); traversal/guard review, not a passing audit run or independent human review |
| New Lean build/audit/fresh replay | `formal/verify_palomar_port.py verify`; every required stage must pass at the hosted source commit and produce a new `results/palomar-port/verification.json` |
| Official full preflight | `.github/workflows/palomar-port.yml`, exact pipeline SHA, `mode: full`, `palomar-standard-v1`; no result inferred from local checks |

## What the independent statement says

For every positive finite tripartite dimension and every positive-definite
complex matrix of trace one, the Challenge defines actual partial traces,
embeds their matrix logarithms into the original tensor product, and forms
the conditional information operator. Its width is the natural logarithm
of the ratio of the matrix's greatest and least eigenvalues. Its coefficient
is explicitly `M²/(exp(-M)-1+M)`, with value two at zero.

The selected claims are the sharp second-moment inequality, the centered
variance inequality with its subtractive information-squared term, the
centered-variance identity, the zero-width endpoint, and both optimality
statements. Each optimality theorem quantifies over every prescribed
positive width and every smaller coefficient, and produces an actual
faithful trace-one matrix of exactly that width. Witness dimensions may
depend on the width and the smaller coefficient.

[ConditionalFluctuationsChallenge.lean](../../formal/ConditionalFluctuationsChallenge.lean)
imports only canonical Mathlib modules. Its intentional proof holes declare
the questions. The separate
[Solution](../../formal/ConditionalFluctuationsSolution.lean) does not import
Challenge and instead proves its same statements using explicit bridges to
the preserved scientific source. The actual centered trace is a statement
definition, not a supplied premise. [SOURCE_MAP.md](SOURCE_MAP.md) records
the correspondence.

All fourteen concrete definitions are fixed statement content in both modules.
`comparator.json` has `definition_names: []`. The Comparator uses that field for
definitions whose bodies may be supplied by a Solution; listing the concrete
matrix, marginal, information, width or coefficient definitions there would
disable their body comparison. The continuation removes that mistake and adds
a verifier guard against its return. The six theorem targets are unchanged.
See [Palomar policy section 2.3](https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md#23-comparator-configuration)
and the [Lean 4.35 Comparator implementation](https://github.com/leanprover/lean4/blob/v4.35.0/src/lake/Lake/Check/Compare.lean).

The selected Comparator scope excludes the broader project's Petz-moment,
entropy-saturation, singular-state, network-lattice and Gaussian statements.
Those sources still undergo the complete migrated-development build and
axiom/kernel checks; this does not turn them into selected Palomar claims.

## Reproduce this edition

The project is `formal/`. It pins `leanprover/lean4:v4.35.0` and official
canonical Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every inherited
Git dependency has its full immutable revision in the committed manifest.
The QICLean path dependency remains inside the repository.

```sh
cd formal
python3 verify_palomar_port.py structure
mapfile -t roots < <(python3 verify_palomar_port.py mathlib-roots)
lake exe cache get "${roots[@]}"
LEAN_NUM_THREADS=1 python3 verify_palomar_port.py verify
```

The source verifier serializes ordinary Lake targets, elaborates the separate
Challenge, runs the historical claim audit and exported-metadata audit, and
executes `ConditionalFluctuationsRawAudit.lean` as a separate program. That
program explicitly loads the full private imported environment and traverses
the stored declaration types and bodies without `collectAxioms` or cached
axiom summaries. The verifier checks the complete 113-module root set, all six
selected and 61 historical claim names, root cardinality and permitted axiom
union. It then runs `leanchecker --fresh` on the full proof umbrella, binds
inputs and dependencies, and hashes project objects before and after replay.
Prior result directories are archived before structural preflight, so a failed
new attempt cannot leave an older pass at the current result path.

Ordinary Lake builds may reuse matching incremental outputs. A clean hosted
checkout is required for the final source edition evidence. The raw scanner is
an executable inspection that trusts Lean's runtime, imported `ConstantInfo`
representation and its own unverified program; it supplements fresh kernel
replay. The Challenge is excluded from the proof umbrella. The official Palomar workflow separately
checks authenticated recursive Challenge provenance, matching declarations
and definitions, the required independent kernel and the full mechanical
profile. A local pass alone does not replace it.

## Preserved history and source licensing

[source-baseline.json](source-baseline.json) binds all 112 historical Lean
files to their original Git blob and SHA256. Module/export changes are
mechanically reversible for body comparison. Any further necessary API
repair must be listed in [compatibility-changes.json](compatibility-changes.json)
and reviewed. The initial visibility migration preserved all bodies; the
current candidate additionally replaces deprecated conditional-simplification
references by their canonical Lean 4.35 names and records further required
import, visibility and API repairs. The new Gaussian `HasLaw` proof independently
discharges measurability and uses the existing proved map equality; it adds no
hypothesis. Project sources retain strict warning-as-error settings. The
vendored package retains its historical warning settings; vendor deprecation
warnings are not treated as errors by the direct local compiler checks. No
theorem hypothesis or conclusion is intentionally changed.

The old verification scripts, `certxiv.json`, manuscript, PDF,
`results/formal/` evidence, QICLean upstream hashes and historical
compatibility patch are retained. The root workflow now runs the new
verifier and writes a distinct evidence directory. Old standalone verifier
commands still assert the old toolchain pin and are historical entrypoints,
not the reproduction path for this branch. Preserve historical main while
this adapter is reviewed and validated; merging it is a separate supervisor
decision.

The complete root CC-BY-4.0 text grants a license to this new project-authored
source edition. It does not retroactively describe the historical repository
as already licensed. QICLean and reused upstream work keep Apache-2.0 and
their original notices; see [NOTICE.md](../../NOTICE.md) and the vendor's
new `PALOMAR_PORT_NOTES.md` beside its unchanged historical provenance.

Willy Nilsson supplies direction, coordination, resources and publication
authorization. ChatGPT performed the mathematics, programming,
formalization, writing and publication-adapter work. No personal proof
verification by Willy or independent human expert review is implied.
