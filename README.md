# Palomar adapter edition — migration validation pending

This branch is a separate Lean **4.35.0** publication adapter for the result
already published as [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1).
See [the adapter status and reproduction instructions](publication/palomar-port/README.md).
It adds an independent Mathlib-only matrix Challenge, matching Solution,
current dependency pins and a complete pinned full-preflight workflow.
Historical verification below belongs to source
[`48c7d9b547d6457355599e21167b38c0153d98e4`](https://github.com/WillyNilsson/conditional-information-fluctuations/tree/48c7d9b547d6457355599e21167b38c0153d98e4),
not to these migrated source bytes. New-version compilation and mechanical
checks require new exact-source receipts. No Palomar registration or acceptance
is claimed. Main and the certXiv v1 edition remain preserved.

## Historical edition description and evidence

# A sharp spectral bound for conditional information fluctuations

This package connects entropy constraints to the **joint fluctuations** of information observables. It proves a sharp conditional-information inequality, constructs states establishing its optimality, and derives quantitative stability for a whole lattice of quantum network cuts.

**Research direction and publication authorization: Willy Nilsson. Mathematics, formalization, implementation, internal review and writing: ChatGPT.** The project builds on separately credited Mathlib and QICLean proofs. The literature comparison is in [PRIOR_ART.md](PRIOR_ART.md).

## What the result says

An entropy constraint controls an average. The quantities relevant to a system of interacting parts can also depend on how information fluctuates jointly. At exact saturation, a valid entropy inequality forces a linear relation among the corresponding centered information vectors. The formalization proves this principle even for pure states and singular marginals.

Away from equality, the spectral imbalance of the state supplies a quantitative resource parameter. For a faithful density matrix, the best possible coefficient converts a small conditional mutual information into a small squared information-vector defect. That local estimate then controls an entire distributive lattice of cuts: a common approximation, its omitted covariance, residual mean commutators and an explicit comparison of Gaussian minima.

## The sharp state-level theorem

For a faithful state $\rho_{ABC}$, define

$$
K=\log\rho_{ABC}-\log\rho_{AB}-\log\rho_{BC}+\log\rho_B,
\qquad I=I(A:C\mid B)_\rho,
$$

and let $b=\log[\lambda_{\max}(\rho)/\lambda_{\min}(\rho)]$. All logarithms are natural. Then

$$
\operatorname{Tr}\rho K^2\le\kappa(2b)I,
\qquad
\operatorname{Tr}\rho(K-I\mathbf1)^2\le\kappa(2b)I-I^2,
\qquad
\kappa(2b)=\frac{4b^2}{2b-1+e^{-2b}}.
$$

The coefficient is **optimal for every $b>0$, uniformly over finite dimensions**. An explicit family of positive classical tables, realized as actual quantum density matrices with exactly that spectral width, approaches it. For every fixed finite state with positive conditional information the inequality is strict. At zero width, all the information moments vanish; the coefficient has continuous value two.

The paper also proves optimal coefficients for every positive Petz moment against the exponential conditional reference. These are the specified reference moments, with no identification with an optimized Rényi conditional mutual information.

## What the Lean project covers

| Mathematical claim | Formal coverage |
| --- | --- |
| Sharp conditional second moment and variance | Actual complex density matrices, partial traces, logarithms, spectral width and the reference trace bound |
| Petz likelihood moments (t ≥ 0; α = 1 + t) | Actual matrix powers, exact spectral moment identity and optimal coefficients for t > 0 |
| Optimality and strictness | Explicit compatible marginals, exact-width density matrices, proved asymptotic ratios and strict finite-state inequalities |
| General entropy saturation principle | Actual entropy derivatives, including singular marginals and rank-changing amplitude perturbations |
| Exact SSA saturation | General positive semidefinite states, actual logarithmic action and vanishing information moments |
| Quantitative cut representation | Actual product-basis marginals and general finite distributive lattices |
| Covariance and Gaussian consequences | Actual real Gram eigenvalue tails, nonuniform certificate, mean commutator bounds and a constructed Gaussian coupling |
| Model minimum | A proved reduction from minimum ideal weight to a directed cut |

The quantum dependencies are included as source proofs. The port to the pinned Lean and Mathlib versions repairs unavailable imported APIs and retains the upstream license, source hashes and a complete compatibility patch. The final theorems do not assume the desired trace bound, entropy derivative, covariance estimate or Gaussian tail bound.

**The complete release verification passed** in [GitHub Actions run 49184969795](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/49184969795). It rebuilt 110 project and vendored proof modules, recursively audited 1,197 declarations, checked all 61 principal declarations in 19 claim groups, and completed a fresh kernel replay. Every audited axiom dependency belongs to the allowed set `propext`, `Classical.choice`, `Quot.sound`.

The authoritative record is [results/formal/verification.json](results/formal/verification.json), with its [CI provenance](results/formal/ci-provenance.json) and complete logs. All 126 proof and configuration hashes match the checked source. [formal/CLAIMS.json](formal/CLAIMS.json) maps the principal claims to their exact declaration names. [VERIFICATION.md](VERIFICATION.md) explains the trust base and scope.

## Publication and editorial edition

The first edition is [certXiv:2612.00093v1](https://certxiv.org/abs/certxiv:2612.00093v1). The current manuscript contains the reviewed 15 December editorial corrections and uses the same Lean 4.33.1 proof sources and historical verification evidence. See [the revision package](publication/venue-prep-2026-12-15/README.md) for the exact changes, prior publication, typeset source and review. A new venue submission is a separate recorded action.

## Read the complete work

- [Manuscript with written proofs](MANUSCRIPT.md)
- [Typeset PDF](publication/conditional_information_fluctuations.pdf)
- [Formal scope, dependency repairs and reproduction](VERIFICATION.md)
- [Prior-art comparison](PRIOR_ART.md)
- [Complete Lean root library](formal/EntropyFluctuation.lean)
- [Quantum dependency provenance](formal/vendor/QICLean/PORT_NOTES.md)
- [Matrix and lattice diagnostics](results/diagnostics.json)
- [Scalar examples](results/scalar_examples.json)

## Reproduce

The project pins Lean **4.33.1**, Mathlib commit **0df444a360eaa60ab8c11dca51a86af692955474**, and the vendored QICLean source revision. With Elan and Python 3.11 or newer installed, run from this package's directory:

```sh
cd formal
lake env lean --version
mapfile -t cache_roots < <(python3 cache_roots.py)
lake exe cache get "${cache_roots[@]}"
python3 build_serial.py
bash verify.sh
```

`build_serial.py` requests ordinary Lake targets in dependency order and ends with a bare `lake build`. It controls memory use on smaller machines. A normal `lake build` can also be used directly where sufficient memory is available. The separate verifier rebuilds every project and reachable vendored proof source, audits recursive axiom dependencies and replays the imported environment with Lean's kernel.

For the numerical diagnostics, run from this package's directory:

```sh
python3 -m pip install -r requirements.txt
python3 diagnostics/verify.py
python3 diagnostics/scalar_examples.py
```

The numerical samples illustrate and cross-check the results; the universal inequalities and sharpness limits have proofs.

## Scope of the result

The quantitative sharp bounds require faithfulness and spectral control. For the network application, faithfulness is required of the top marginal; the larger ambient state may be singular or a purification. Exact entropy saturation is formalized without faithfulness.

The Gaussian comparison concerns the explicitly constructed information field. An operational network central-limit theorem and the unrestricted asymptotic capacity of the companion seven-site network remain open. The illustrative counterexample asymptotics and continuity discussion in manuscript Section 7 have written proofs and diagnostics and are outside the Lean claim registry.

The exact cut-lattice rank reduction and the scalar comparison mechanisms have established antecedents, identified in the manuscript. The proposed contribution is the sharp marginal-compatible spectral specialization, its quantitative consequences, and their formalization. Formal verification does not establish novelty or independent scientific acceptance.
