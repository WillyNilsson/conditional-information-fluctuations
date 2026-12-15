# Conditional port imported-interface audit review

**Result: the exact final audit-helper patch passes this bounded review. Full-project hosted verification remains pending.**

The reviewed candidate is `formal/ConditionalFluctuationsAudit.lean`, SHA256 `200a5a9ee44e33dae70b61dbe98558c2d0f960b905826ab35890fe502cf91c97`, based on public commit `5f56070eacf8cdd66d24882be364c25daadf5129`. The owner's production copy matches the reviewed candidate. This receipt records a read-only review; the reviewer ran no Lean commands or project builds.

## What the patch changes

The exported audit keeps its original module/constant inventory and calls to `collectAxioms`. It separately imports `ConditionalFluctuationsPort` with explicit `OLeanLevel.private` and retrieves the actual kernel `ConstantInfo` through `fullEnv.checked.get.find?`. It uses that underlying declaration to reject real project axioms and to report declaration kind and type.

The initial proposal lacked an explicit cross-view signature binding. That finding is resolved in the final candidate: missing ordinary or private entries fail, both names must equal the enumerated name, and the type and universe-parameter lists must match. The declaration kinds may differ because the intended case is an exported axiom-shaped interface backed by a proved theorem. These missing/mismatch branches were inspected statically; no separate injected corruption fixture was run.

The explicit project-axiom rejection remains. The only allowed axioms remain `propext`, `Quot.sound`, and `Classical.choice`. The raw-body helper is byte-identical to the public base, including its complete-private root inventory and dependency traversal.

## Bounded evidence inspected

| Check | Actual recorded result |
| --- | --- |
| Positive transitive-import probe | Ordinary frontend and checked views report `axiomInfo`; full-private lookup reports `thmInfo`. |
| Original exported audit on positive fixture | Exit 1: incorrectly rejects `public_theorem` as a project axiom. |
| Final exported audit on positive fixture | Exit 0; exactly two exported roots; theorem `True` and definition `Nat`, both with no axioms. |
| Genuine-axiom probe | `forbidden_axiom` remains `axiomInfo` in all three views. |
| Final exported audit on genuine-axiom fixture | Exit 1 with the explicit project-axiom error. |
| Unchanged raw audit on positive fixture | Exit 0; three roots, including `hidden_witness`; no reachable axioms. |
| Unchanged raw audit on negative fixture | Exit 1 with the forbidden raw-body axiom dependency. |

The reviewer independently checked all 41 baseline file hashes and sizes, all 11 initial command/log bindings, both final candidate/log bindings, the identical positive/negative final candidate bytes, and the production copy. All bindings match. The fixture drivers set an isolated per-case `LEAN_PATH`, use pinned Lean 4.35, enable warning-as-error, and bound each command to 30 seconds. The unchanged source of `marginalAB_posSemidef` contains an explicit theorem proof.

## Why the lookup distinction is justified

The pinned Lean 4.35 primary implementation explicitly permits an exported theorem to have an axiom representation. Its private-level import loads all module data transitively, and its richer-declaration comparison binds names, types, and universe parameters. The local `Lean/Environment.lean` sections `OLeanLevel`, `importModulesCore`, `subsumesInfo`, `finalizeImport`, and `importModules` were reviewed. The separate `Lean/Util/CollectAxioms.lean` implementation confirms that the existing exported audit uses imported cached axiom metadata, with a checked-environment fallback. The patch preserves that contract; the unchanged raw audit remains the independent stored-body traversal.

Exact primary-source and fixture hashes are recorded in `review.json`. This is source inspection of the pinned implementation, not an independent formal verification of Lean or of the audit algorithm.

## Remaining verification boundary

At public `5f56070`, the official selected-target preflight passed, while the complete-source workflow compiled all 113 build steps and then failed at the exported declaration-kind guard. The complete raw audit and fresh replay were not reached. This receipt leaves those dated facts unchanged.

The bounded fixtures establish the repaired lookup and rejection behavior for the tested transitive module cases. They do not establish a complete-project audit pass. The exact successor must complete its hosted source gate, unchanged raw scan, fresh replay, and its own official preflight before intake. There is no remaining code-review blocker for this exact helper patch.
