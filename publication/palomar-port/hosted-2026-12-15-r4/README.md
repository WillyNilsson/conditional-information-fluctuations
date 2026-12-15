# Fourth hosted attempt and imported-interface audit repair

At `5f56070eacf8cdd66d24882be364c25daadf5129`, tree
`d0cbd7990f71c41cc6352daa1fd123042d7dafdb`, the official Palomar preflight
passed. The separate source workflow compiled all 113 proof modules and
completed the independent Challenge build and historical audit, then
failed in the exported audit's declaration-kind guard. These are distinct
results from the observation at 03:24:38 UTC on 15 December 2026.

| Gate | Actual result at the parent commit |
| --- | --- |
| [Source run 49453547832](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49453547832) | Failed after 113 successful module builds, the Challenge build, and the historical audit. |
| Historical audit | 950 distinct declaration rows; all 61 historical claims present; only `Classical.choice`, `Quot.sound`, and `propext` in the axiom union. |
| Exported audit | Rejected `EntropyFluctuation.ConditionalTraceMass.marginalAB_posSemidef` as a project axiom because it inspected an imported theorem interface. |
| Complete raw-body scan and fresh replay | Not reached; their logs and the final source-pass receipt are absent. |
| [Official run 49453548233](https://github.com/WillyNilsson/conditional-information-fluctuations/actions/runs/49453548233) | Passed through the pinned full preflight, with six selected theorems and `definition_names=[]`. |
| Comparator and additional kernels | Lean accepted the solution; con-ron accepted 60,952 exported declarations with `--verified`; NanoDa accepted. |
| Numerical job | Passed separately; its ZIP was not downloaded for this observation. |

Only the two push runs above were observed for this head. There was no
observed pull-request-event run to report. The official report has no
warnings, errors, or untrusted Challenge sources. It records pipeline
`e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. This is a preflight result,
not venue intake or a complete-source verification pass.

## Imported theorem interfaces and the bounded repair

The unchanged source of `marginalAB_posSemidef` contains an explicit proof.
A small real transitive-import fixture reproduced the failure: both the
ordinary frontend view and its checked kernel view represented a proved
theorem as `axiomInfo`, while a separate import at `OLeanLevel.private`
returned `thmInfo`. Merely switching the ordinary lookup to `checked`
would therefore leave the demonstrated failure unresolved.

The successor changes only `formal/ConditionalFluctuationsAudit.lean`
among the 142 frozen proof and configuration inputs. It separately imports
the proof umbrella at `OLeanLevel.private` and checks the actual declaration
through that environment's checked kernel view. The ordinary and private
entries must both exist, both names must equal the enumerated name, and
their structural types and universe parameters must match. A missing or
mismatched entry raises an error. Declaration kinds may differ because
the intended case is an axiom-shaped interface backed by a proved theorem.

The original exported module/constant inventory, `collectAxioms` calls in
the original command environment, permitted-axiom list, Challenge guard,
empty-audit guard, and genuine project-axiom rejection are preserved.
The raw helper remains a separate unchanged traversal of stored private
and generated declaration bodies. All mathematical sources, fixed
definitions, theorem statements, strict options, dependencies, and
workflows are unchanged. The exact reviewed audit file has SHA256
`200a5a9ee44e33dae70b61dbe98558c2d0f960b905826ab35890fe502cf91c97`.

## Actual bounded checks and independent review

The fixtures use the existing pinned Lean 4.35 executable, isolated tiny
compiled modules, warnings as errors, and a 30-second limit per command.
No project or dependency rebuild was started locally.

| Fixture | Recorded result |
| --- | --- |
| Original exported audit on proved transitive theorem | Exit 1; reproduced the false project-axiom rejection. |
| Final exported audit on the positive fixture | Exit 0; two exported roots, one theorem and one definition. |
| Genuine project axiom | All three views report `axiomInfo`; final exported audit exits 1 with the project-axiom error. |
| Unchanged raw helper on positive fixture | Exit 0; three roots including the private `hidden_witness`; 12 reachable declarations and no reachable axioms. |
| Unchanged raw helper on genuine-axiom fixture | Exit 1; reports the forbidden raw-body axiom dependency. |

`fixture-check.json` preserves the original 11 command results and 41 file
bindings. `final-fixture-check.json` preserves the two final candidate
checks after the signature guard was added and verifies the unchanged
baseline bindings. The final positive run took 12.756 seconds; the genuine
axiom rejection took 9.295 seconds. Signature-mismatch rejection was
reviewed statically; no injected signature-corruption fixture was run.

`audit-interface-fixtures-final.tar.gz` preserves 47 fixture files,
including the original and final audit sources, probes, logs, reports,
and compiled module companions. Its SHA256 is
`f63d152ad678e713eb53dbe135a3be56d050b4751e3fe3ff2538e44a4c6dff65`;
the separate manifest binds every member. The two fixture-driver scripts
preserve the original commands and local paths used to produce the
records. `raw-helper-api-compile.json` also preserves the earlier bounded
compilation of the unchanged raw helper, which checked its Lean API use
without running a project traversal.

The four files in `independent-review/` are copied verbatim from a second
AI reviewer's read-only review. That reviewer checked the exact final
production bytes, pinned Lean implementation, fixture/log bindings,
genuine-axiom rejection, and private-helper coverage, and found no
remaining code-review blocker. The parent supervisor separately read
and approved the final diff. These reviews and tiny fixtures do not
establish a full-project source-audit pass.

## Archive binding and remaining gates

The two original hosted ZIPs are preserved unchanged. `artifacts.json`
binds their exact runs, head, GitHub archive digests, and every member
digest. All 113 source-build log hashes match; the source progress map
matches the previous 142-input freeze. The completed historical audit
is retained separately from the failed exported audit and the unreached
raw audit. `observation.json` preserves the dated split outcome verbatim.
All earlier evidence packets and freezes remain unchanged.

`source-freeze.json` records the new 142-input freeze. `structure.json`
is a source-inventory check only. The successor needs its own exact-head
complete source workflow, all three audits, fresh replay, and pinned
official preflight. The parent commit's official pass does not certify
this successor. The PR remains draft and intake remains blocked.

The port remains descended from historical public parent
`48c7d9b547d6457355599e21167b38c0153d98e4`. Current editorial main
`6e5b2f65884d942e1e48b3acfcfffb5bbe7c61b9` is separate. Reconciling the
versioned historical certXiv/Lean 4.33.1 entrypoints is still a merge gate,
even if the independent Lean 4.35 port later passes its hosted checks.
