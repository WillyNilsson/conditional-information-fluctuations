# Formal verification and reproducibility

This document describes the evidence produced by the formal project. **The complete release verification passed** in [GitHub Actions run 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795), checking commit `92d861ef2b17c14af122e570b3e23000b6196cfe`. The authoritative machine record is [`results/formal/verification.json`](results/formal/verification.json), generated only after the complete rebuild, recursive axiom audit and fresh kernel replay succeed.

## Later version-1 venue replay

The preserved standalone source [`48c7d9b547d6457355599e21167b38c0153d98e4`](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/48c7d9b547d6457355599e21167b38c0153d98e4) earned TCB-0 in [certXiv job `job-168113a27555`](https://certxiv.org/api/v1/jobs/job-168113a27555), completed at 19:13:39 UTC on 14 December 2026. The [public machine report](https://certxiv.org/objects/verifications/job-168113a27555/TKYTJKNBQD6YS7VAV4KAEZRDTA/report.json) records a successful build and Lean 4.33.1 kernel replay at that exact commit. Its Merkle root is `158f601d80c1d14a931a316f3d0377b573e179bf1d37ac41198ae0bab14be37d`.

This venue run used the ordinary `leanchecker` command. The historical fresh replay below is a separate receipt. A subsequent source audit matched all 126 historical proof/configuration hashes, all 110 rebuilt source hashes and all 112 command-log hashes to the files at the standalone commit. The historical `kernel-replay.log` contains a start message; successful completion is recorded by the structured receipt's zero exit code and log hash, not by a final line in that log.

At the 19:16:58 UTC public observation, the venue listed 61 compiled Lean files, 50 detected theorem names and 15 generic verified declaration records. Its nineteen author claim mappings remained unlinked to standing declaration checks. These counts describe different evidence scopes and do not replace the repository's recursive audit of 1,197 declarations and 61 named declarations in nineteen claim groups. The venue did not run the Python diagnostics. Its scanner's noncrediting of 48 vendored files is not itself a proof-failure report; the separate source-rebuild receipt supplies the wider provenance evidence.

The AI review `rev-129065bd2658`, created at 18:58:22 UTC, predates this completed replay. Its request for evidence of a successful run should be read alongside the later report. The review and machine verification are not independent human review or novelty certification. The nineteen venue claim mappings still need a supported evidence-linking mechanism; they are not described here as venue-verified claims.

## Completed release evidence

| Check | Recorded result |
| --- | --- |
| Ordinary Lake build | Passed on the isolated CI runner |
| Forced source rebuild | 110 modules: 60 authored modules, the root module and 49 required QICLean modules |
| Recursive axiom audit | 1,197 declarations, including 1,008 theorem declarations and generated helper theorems |
| Main claim coverage | All 61 named declarations in the 19 registered claim groups |
| Imported source graph | 3,324 non-core modules resolved |
| Pinned Git dependencies | All nine at their lockfile revisions, with clean source checkouts |
| Fresh kernel replay | Exit status zero; 506.034 seconds |
| Release binding | All 126 hashed proof, configuration and provenance files match the completed run |

The [CI provenance record](results/formal/ci-provenance.json) identifies the source commit, workflow, job and downloaded artifact digest. The published evidence includes every command log and the audited declaration types. The [verification history](results/verification-history.json) also records the initial audit-formatting failure and its repair. The final release evidence comes from the complete isolated CI run; the interrupted local release replay is not represented as a successful replay. Subsequent documentation and standalone packaging changes do not alter any of the 126 bound formal-source files.

## The mathematical object being checked

The central declarations concern an actual finite complex matrix `ρ`, with hypotheses `ρ.PosDef` and `ρ.trace = 1`. Its marginals are entrywise partial traces. The conditional reference is the matrix exponential of the sum and difference of those marginal logarithms. The logarithmic condition number is defined from the actual least and greatest eigenvalues of `ρ`.

The reference mass bound is derived from proved quantum data processing and the unnormalized Klein inequality. It is not a premise of the final state-level theorem. The spectral overlap law, its first and second moments, its positive Petz moments, and the partial-trace order bounds are proved before they are used in that theorem.

The optimality results construct genuine diagonal density matrices. Positivity, unit trace, actual marginals, functional calculus, the exact condition number and the asymptotic moment ratios are all part of the proof. The existential counterexamples to every smaller coefficient are therefore state-level counterexamples, rather than arbitrary scalar distributions that might fail to come from compatible marginals.

The separate entropy-saturation principle covers arbitrary positive semidefinite states and pure states. It assumes that the stated affine entropy inequality is valid, and proves its consequence at saturation. Its proof includes the entropy derivative at singular marginals, even under rank-changing amplitude perturbations. The exact SSA specialization supplies validity from the included full strong-subadditivity proof. These exact boundary results require no faithfulness. The positive-information strictness theorems for the quantitative bounds are also formalized; positive Petz strictness requires a strictly positive order parameter.

The network endpoints construct their cut marginals and observables from one actual density matrix on a finite product basis. The faithful state in these endpoints is the top marginal. Proved covariance and norm isometries transport the result to any larger positive semidefinite ambient state, including a purification. The general distributive-lattice, actual Gram eigenvalue-tail and Gaussian-coupling arguments are connected to this physical construction.

[`formal/CLAIMS.json`](formal/CLAIMS.json) maps the principal claims to exact Lean declaration names. The verification script requires every listed declaration to occur in the imported recursive audit. The audit also records the declaration types, so a reader can inspect the hypotheses of the checked statements directly.

## Dependency chain

The project pins **Lean 4.33.1** and **Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`**. The quantum data-processing proof comes from a selected source closure of **QICLean commit `f806e295e00dfeae30ab0c6610dbf9083333d3bc`**, ported to those pinned versions. Its original Apache-2.0 license and copyright notices are retained in [`formal/vendor/QICLean`](formal/vendor/QICLean).

The vendored package records its upstream source hashes and compatibility changes. The port replaces unavailable APIs with proofs in the pinned environment. Mathlib source changes were not required. Two apparent Mathlib errors during development disappeared when the direct checks used Mathlib's actual `autoImplicit` and `maxSynthPendingDepth` settings; the original Mathlib sources were restored and checked.

The verifier checks that every Git dependency, including Mathlib and the tactic packages, is exactly at its lockfile revision and has no source changes. Every project module and every reachable vendored QICLean module is rebuilt from source. Available pinned Mathlib cache artifacts can be reused; missing imports are resolved recursively and compiled using their package settings. The final fresh replay checks the resulting imported proof environment again.

## What the verification command does

Run the following from this package's `formal` directory after installing Elan:

```sh
lake env lean --version
mapfile -t roots < <(python3 cache_roots.py)
lake exe cache get "${roots[@]}"
python3 build_serial.py
bash verify.sh
```

The cache is an optimization. If an import is absent, `verify.sh` attempts to compile its source. Python 3.11 or newer is required for the verification driver. The ordinary Lake build is also checked: `build_serial.py` requests standard module targets in dependency order to control memory, then runs a bare `lake build`. Its receipt is `results/formal/lake-build.json`. Both stages require the same frozen proof/configuration hashes and pinned dependency snapshot. A normal `lake build` can also be used directly for ordinary compilation; the release verifier requires the recorded driver receipt.

If the execution session interrupts a release rebuild, `bash verify.sh --resume` can reuse completed module checks only when the frozen sources, dependency revisions, compiler command, log hash and compiled artifact hash all match. The recursive axiom audit and fresh kernel replay still run. An interrupted run never produces a successful verification receipt. A new ordinary build clears previous success receipts so they cannot be mistaken for the current state.

The command performs these gates in order:

1. Resolve the full import graph and reject a project module omitted from the root library.
2. Reject proof placeholders, new axioms and `native_decide` in the project and reachable vendored proof sources, with comments and strings excluded from this source scan.
3. Rebuild all project and vendored modules sequentially. The project treats warnings as errors.
4. Recursively collect the axioms of every project declaration, including private implementation declarations and all the imported results on which they depend.
5. Require every declaration in the claim registry to have appeared in that audit.
6. Run `lake env leanchecker --fresh -v EntropyFluctuation`, replaying the complete imported environment into an empty Lean environment.
7. Check that the proof source hashes did not change during the run, then write the evidence record.

The allowed foundational axioms are `propext`, `Classical.choice` and `Quot.sound`. These are Lean's ordinary classical and quotient foundations. A `sorryAx` dependency or any additional axiom fails the gate. The fresh replay uses Lean's own kernel; it is not a second, independently implemented proof checker.

Each command's log, exit status and duration are recorded. The source hashes identify exactly which files were checked. The public GitHub workflow repeats the rebuild and audit and publishes its own logs as workflow artifacts.

## Numerical diagnostics

The matrix diagnostic independently constructs 300 complex faithful tripartite states over three dimension choices and five spectral widths. It checks the raw and centered inequalities, the stronger reference-mass estimate, the spectral endpoint and the actual spectral-law moment identities. Six additional states exercise an exact quantum Markov product and perturbations of it. Five lattice examples check marginal logarithms, reconstruction, covariance tails and imaginary covariance.

High-precision scalar calculations check the explicit sharpness family and positive Petz moments. The separate scalar examples also evaluate the counterexamples showing why a spectral resource assumption is needed. Their outputs are [`results/diagnostics.json`](results/diagnostics.json) and [`results/scalar_examples.json`](results/scalar_examples.json).

From the package root:

```sh
python3 -m pip install -r requirements.txt
python3 diagnostics/verify.py
python3 diagnostics/scalar_examples.py
```

These computations are diagnostics. The universal bounds and asymptotic sharpness depend on the mathematical proofs, not on the finite test samples.

## Interpretation of the evidence

Compilation and kernel replay establish the encoded theorems under their stated hypotheses. The claim registry and manuscript should be read together when assessing whether the formal statements match the intended physical question. Faithfulness means positivity on the entire space of the state to which a quantitative spectral bound is applied; dropping zero eigenvalues is not an allowed replacement for that hypothesis. In the network application, that state is the top marginal, and the ambient state may be singular.

The illustrative counterexample asymptotics and continuity discussion in manuscript Section 7 retain written arguments and numerical diagnostics. They are outside the Lean claim registry. The mathematical results listed in that registry have direct declarations and audited dependency chains.

The Gaussian comparison concerns the explicitly constructed Gaussian field. It supplies no operational quantum network central-limit theorem or unrestricted capacity formula. The companion seven-site asymptotic capacity question remains open.

The prior-art review is a bounded primary-source literature audit. Neither the formal checker nor the numerical diagnostics establish novelty, practical significance, human peer review or scientific acceptance.

Research direction and publication authorization: **Willy Nilsson**. Mathematical development, formalization, implementation, internal review and writing: **ChatGPT**, with the separately credited upstream Mathlib and QICLean proofs and contributors.
