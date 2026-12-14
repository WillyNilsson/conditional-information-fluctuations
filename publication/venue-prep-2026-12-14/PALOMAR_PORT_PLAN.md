# Palomar interface and port assessment

Current scientific source: `7014513c7c18b0f4ed82a95111835bd0be97ad90`. This is a bounded preparation assessment, not a valid submission package or a successful registry run.

The supervisor inspected the live [submission instructions](https://palomar-registry.org/how-to-submit) and [machine-readable guidance](https://submit.palomar-registry.org/llms.txt), reporting registry policy commit `948d98a183daabdf3936c9524d3900ebe896d790` and pipeline commit `e54accd4d2753bddebc7a485cad6f6ca73ec6df5`. Refresh the official rules before implementation and submission.

## Observed blockers

| Requirement | Current source |
| --- | --- |
| Allowed toolchain, minimum `v4.35.0-rc2` in the observed policy | The verified project pins Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. A checked upgrade is required. |
| `module` on every regular committed Lean file, including the separately declared substantive source | All 112 committed Lean files lack the module header. They include project proofs, vendored QICLean and audit helpers. A thin wrapper cannot hide this substantive source. |
| At most 10,000 physical lines per regular committed Lean file | Every current file passes this size bound; the largest has 999 lines. |
| Separately readable Challenge, at most 1,000 lines and 100 KiB, with only allowlisted imports throughout its closure | No candidate Challenge exists yet. The scientific definitions can be expressed with Mathlib matrix/functional-calculus definitions and entrywise partial traces, but the new-version declaration and import closure must actually compile and be inspected. |
| Matching Challenge/Solution declarations, `comparator.json`, `formalization.yaml`, and pinned full workflow | No checked adapter or full Palomar workflow receipt exists for this project. The historical CI run is a different verification process. |

## Preserve the exact mathematical target

The initial Challenge should express the ordinary second-moment/variance bound for an actual faithful trace-one complex matrix and its sharpness for every prescribed positive width. Retain the actual partial traces, matrix logarithms, global extreme eigenvalues, all finite positive subsystem dimensions and natural-log normalization.

Use the exact declarations and audited types in [principal-claims.json](principal-claims.json) as the target contract. The source endpoint `EntropyFluctuation.ConditionalTraceMass.conditional_second_moment_spectral` assumes only `rho.PosDef` and `rho.trace = 1`, in addition to the nonzero dimension instances. The sharpness endpoint `EntropyFluctuation.Sharpness.exists_quantum_secondMoment_violation` quantifies over every positive `b` and every `c < kappa(2*b)`, and supplies the actual matrix and exact-width proof.

A prospective Challenge can define the tuple index, matrices, partial traces and tensor lifts entrywise; use Mathlib's `CFC.log`, matrix trace, positivity and Hermitian eigenvalues; define `K`, `I`, `Q`, the centered variance, spectral width and the continuous coefficient. These are statement definitions rather than imported project proofs. The Challenge must not import `EntropyFluctuation` or `QICLean`, directly or transitively. The observed current contribution policy also permits pinned CSLib, but this statement does not need it.

The Solution can import the pinned scientific proof closure and establish explicit equivalence between the Challenge definitions and the original definitions. Prove the exact Challenge statement using the preserved state-level endpoints. Do not replace the target by a scalar bound, assume the reference-mass conclusion, omit the physical marginal correspondence, or quietly discard sharpness.

## Bounded migration sequence

1. Select an actually allowlisted Lean/Mathlib pair and record their exact revisions. Port in an isolated branch while preserving the original verified source and all historical receipts.
2. Introduce the module-system headers and public export boundaries across the substantive source, including the vendored dependency subset. Rebuild the smallest dependency closure first. Check that theorem types and hypotheses remain unchanged; preserve QICLean's license, original hashes and the compatibility patch history.
3. Compile the independent Challenge with its complete allowed import closure. Compile the Solution and prove the definition-correspondence bridge. Compare exact statements, including sharpness, with the original audited contract.
4. Rebuild and audit the migrated scientific closure, then perform fresh kernel replay. The existing 4.33.1 result does not verify the upgraded environment.
5. Add matching comparator and formalization metadata, pin the approved reusable `PalomarSubmission` workflow and pipeline commit, and run `mode: full` with `execution_profile: palomar-standard-v1`. Inspect the actual completed workflow and intake requirements before any submission.

No mass source rewrite, toolchain change, uncompiled Challenge/Solution or replacement verification receipt was introduced during this preparation. The complete Hexagon pdfLaTeX source package can be assessed independently while the Palomar migration remains a separate bounded task under the supervisor.
