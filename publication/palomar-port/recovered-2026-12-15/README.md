# Supervisor continuation: conditional-information Palomar draft

This is the 15 December 2026 continuation of the unpublished Lean 4.35.0
adapter. The public historical base is
`48c7d9b547d6457355599e21167b38c0153d98e4`. Supervisor v2's recovered local head
was `d68f0db7a382e71784a2552609096bf97a731ee9`, following `1d15d51`.
The original checkout, uncommitted changes and failed attempts remain intact.
No external submission or GitHub mutation was performed by this continuation.
The supervisor owns draft publication and subsequent readiness decisions.

## What changed

- Recovered five uncommitted vendor compatibility repairs and their provenance.
  The canonical positive-linear-map theorem replaces a conflicting public
  compatibility name; its historical proof remains as a private legacy theorem.
  The other repairs update implicit arguments, expose unchanged helper bodies
  needed by public definitions, and import the actual canonical modules that
  supply unchanged proof dependencies.
- Repaired `GaussianCoupling`: explicitly import Gaussian Fernique facts and
  construct `HasLaw` from the existing map-equality theorem plus separately
  discharged measurability. The repaired file actually compiled with strict
  project flags, first in8.874s and again in94.925s during the monitored run.
- Corrected `definition_names` to the empty list. All fourteen explicit matrix,
  partial-trace, information, width and coefficient definitions remain fixed
  and identical in Challenge and Solution. All six theorem targets remain the
  same. The source verifier rejects a return of fillable definition holes.
- Distinguished the exported metadata audit from a new direct private-body
  audit. The latter loads the complete private imported environment and walks
  actual expression/declaration fields without cached axiom metadata. Its
  independent AI code review found no missing expression or declaration case.
  It is an executable inspector, not a separately verified kernel or algorithm.
- Archived prior output before structural validation, preventing a failed
  preflight from leaving a stale success marker at the current result path.
  An intentional structural-failure regression fixture passed.

The lexical statement check in `statement-preservation-check.json` found no
hypothesis or conclusion changes across the21 historical files with recorded
compatibility changes, allowing only the documented helper rename. It also
checked exact equality of the fourteen-definition source block. This is a
source comparison, not a substitute for elaboration or Comparator.

## Exact local validation boundary

The complete structure check reports117 regular Lean files:112 historical
files and five adapter/audit files. The proof umbrella contains113 modules;
the independent Challenge and three audit programs are separate targets.

Round4 authenticated86 predecessor compiler successes and freshly compiled the
repaired Gaussian module, for87/113 successful proof modules. Authentication
requires the same source and recursive local-source closure, clean immutable
Git dependency revisions, compiler command and flags, main object hash, and
original successful log hash, following earlier reuse receipts recursively.
Current companion object hashes are recorded; the predecessor did not retain
original companion hashes, and no older companion hash receipt is invented.
The local evidence therefore remains narrower than a clean hosted build.

Project files use warning-as-error compilation. The vendor package retains
its existing warning settings; vendor deprecation warnings are not fatal in
the recorded direct checks. Neither the old certXiv receipt nor local source
hashes alone certify this new toolchain edition.

| Attempt | Actual outcome |
| --- | --- |
| Recovered predecessor |86 successful modules; failed at Gaussian with missing imports/new API requirements |
| Continuation round1 |46 fresh successful module compilations; intentionally interrupted while replacing redundant rebuilding with authenticated reuse |
| Continuation round2 |46 reused successes and one newly compiled module; interrupted to correct the receipt-chain log lookup |
| Continuation round3 |86 authenticated reused successes; interrupted after sustained I/O without progress in the Gaussian rebuild |
| Continuation round4 |86 authenticated reused successes plus successful Gaussian compile; CanonicalGaussian terminated by signal9 with an empty compiler log |
| Continuation round5 |87 authenticated reused successes; interrupted immediately after learning that another agent's bounded environment diagnostic was already running |

Round4's resource monitor observed repeated multi-gigabyte file reads and a
worker waiting on file pages. This supports an environment/resource boundary;
it does not conclusively identify the cause of signal9. The next uncompiled
module is `EntropyFluctuation.CanonicalGaussian`. No worker remains running.
The interrupted private-body prototype is also retained as an unsuccessful
attempt, not an audit result.

The complete Solution compilation, all current audits, full fresh kernel
replay, actual Comparator result and protected full Palomar workflow remain
**unpassed**. A local `bubblewrap` namespace probe was denied by the execution
environment; no sandbox disabling or substitute preflight was used. This
edition is blocked from Palomar intake until the exact published draft commit
passes every required hosted gate.

## Preserved evidence

| File | Scope |
| --- | --- |
| `workspace-recovery.json` | Original local branch/head and the six recovered modified tracked files |
| `prior-progress.json` | Original predecessor's last unsuccessful direct-validation receipt |
| `predecessor-failed-attempts.tar.gz` and its manifest | Exact copied predecessor attempt logs/receipts, with every member hash verified after archiving |
| `predecessor-comparator-finding/` | Dated original finding and candidate-source hash snapshot |
| `predecessor-comparator-snapshot.tar.gz` and its manifest | Original observed Challenge, Solution, verifier, metadata and comparator source bytes; archived to keep historical Lean snapshots outside the live source inventory |
| `gaussian-coupling-compile.json` and `.log` | Actual strict successful repaired-module check; no whole-project claim |
| `continuation-validation-attempts.tar.gz` and its manifest | All five continuation attempts, compiler logs, resource samples, separate terminal observations, and exact local validation driver scripts |
| `palomar-raw-audit-review.json` | Independent AI review of the raw walker and verifier; no proof execution by the reviewer |
| `verifier-stale-pass-regression.json` | Passing intentional-failure fixture for result-marker hygiene |
| `statement-preservation-check.json` | Bounded lexical signature and exact definition-block comparison |
| `source-freeze.json` | Final proof/configuration input hashes and source inventory for review; does not assert a proof-validation pass |

Original logs retain their original absolute paths. Archives contain only
relative member names; their manifests bind the preserved bytes. The local
validation drivers are diagnostic recovery tools tied to the recovered cache
layout. The supported reproduction path is the committed source verifier and
hosted workflow, not those machine-specific drivers.

## Hosted route

Publish the dedicated draft branch
`supervisor/2026-12-15-conditional-palomar-port` from the historical base. The
ordinary `verify.yml` workflow runs on push and pull request, explicitly
checking out the PR head SHA (or push SHA) in both jobs. Its formal job
fetches the locked canonical cache, builds every proof target, builds the
independent Challenge, executes all three audits, and performs a complete
fresh replay. Its separate diagnostics job reruns the numerical experiments.

`palomar-port.yml` runs on this branch push and on pull requests. It invokes
`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml` at
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, using `mode: full`,
`palomar-standard-v1`, `formal/comparator.json` and the explicit PR head commit.
This is the required official protected pipeline, including recursive
Challenge provenance and matching of the fixed statement definitions.

The branch remains a separate edition. Do not merge it over the historical
Lean4.33.1 entrypoints or replace certXiv v1 artifacts as part of this draft.
The supervisor's disjoint old-toolchain manuscript editorial work is not
included. Willy Nilsson supplies direction, resources and publication
authorization; ChatGPT performed the continuation, code and documentation.
