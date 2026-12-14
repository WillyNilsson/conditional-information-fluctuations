# QICLean dependency closure for conditional trace mass

## Provenance

This package vendors the 49-module source import closure of
`QICLean.Entropy.Relative.LiebTraceExponential` and
`QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef` from
[QICLean](https://github.com/LionSR/QICLean) commit
`f806e295e00dfeae30ab0c6610dbf9083333d3bc`. Original copyright notices and
the Apache-2.0 license are retained. The vendored package is a dependency
subset, not a copy of the complete upstream project. The local `QICLean.lean`
aggregator imports only these two endpoint modules; it is newly supplied for
this subset and is not represented as an unchanged upstream source file.

The original snapshot targets Lean `v4.37.0-rc2` and Mathlib
`0c200c9b54fe785fbaeea52be8f47c60245788bc`. This backport targets the parent
project's Lean `v4.33.1` and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Its Lake elaboration options
match upstream QICLean: `relaxedAutoImplicit=false`,
`maxSynthPendingDepth=3`.

## Compatibility changes

- Update eight imports from the newer `Mathlib.Basic.Complex.Basic` path
  to `Mathlib.Data.Complex.Basic`.
- Translate the newer conditional simplification theorem names
  `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right` to the
  corresponding pinned-version names `if_pos`, `if_neg`, `dif_pos`,
  `dif_neg`.
- Retain the imports of `QICLean.Init.Irreducible` but remove its obsolete
  v4.37 reducibility metaprogram. The pinned Mathlib source already declares
  every target with `irreducible_def`, so no replacement declarations or
  axioms are required.

- Add the missing `Matrix.reindexStarAlgEquiv` API from the existing
  `reindexRingEquiv`, proving star and scalar preservation by reflexivity.

- Scope classical equality resolution to one trace-adjoint declaration
  whose older reindexing API requires `DecidableEq`. No mathematical
  hypothesis is added.
- Derive closedness of the positive-semidefinite matrix cone from the
  existing `CStarAlgebra.isClosed_nonneg` theorem, replacing an unavailable
  newer convenience lemma. The resulting density-matrix compactness
  theorem is unchanged.

- Use the pinned-version continuous-map coercion and linear-map APIs
  (`ContinuousMap.coe_*` and `ContinuousMap.coeFnLinearMap`) in the
  diagonal functional-calculus proof.
- Supply the nonzero exponent proofs required by the older
  `CFC.rpow_rpow` API at the square-root/fourth-root calls. Split the zero
  exponent case in the general matrix-power composition theorem, keeping
  its statement valid for every real exponent.
- Reprove the equal-dimensional isometry surjectivity step using the
  finrank of the range and `Submodule.eq_top_of_finrank_eq`, replacing a
  newer convenience theorem. Scope classical equality resolution at the
  accompanying reindexing declaration. The original theorem statements
  and dimension hypotheses are preserved.
- Supply the two explicit operator arguments of the pinned
  `ContinuousLinearMap.le_def`, and use `FiniteDimensional.complete` to
  install the already proved completeness instance in the subspace
  closeness equivalence. Use the pinned name
  `Submodule.closed_of_finiteDimensional` in the energy-minimizer proof.

- Activate the existing `Matrix.Norms.L2Operator` scope in the two
  Bochner-integration helper modules. This supplies the pinned C⋆-algebra
  closed-order topology for the same operator norm already selected by
  their local normed-space instances. Add the explicit pinned Mathlib
  continuous-functional-calculus order import to `LiebOperatorConcave`,
  where that closed-order instance is no longer transitively imported.

- Prove the scalar-kernel continuity helper directly by continuity of
  multiplication, addition, and inversion on `t + x > 0`. This preserves
  its original statement for every real exponent despite the older
  two-variable convenience lemma imposing an unnecessary exponent
  restriction. Use the pinned subtype-continuity and spectrum-compactness
  argument conventions in the same module.
- Supply the missing `PositiveLinearMap.norm_map_star_mul_le` theorem
  from a positive functional's pre-inner-product core and the ordinary
  Cauchy--Schwarz inequality. The original purely algebraic assumptions
  are preserved: no C⋆-algebra or normed-space assumption is added to the
  downstream annihilation and compression theorems. The core construction
  is adapted from Gregory Wickham's Apache-2.0 Mathlib GNS construction,
  with attribution retained in the modified source.

No Mathlib source patch is required. Direct compiler checks must apply
Mathlib's own Lake options (`autoImplicit=false`,
`maxSynthPendingDepth=3`); otherwise generic scalar-action elaboration can
fail despite the original source being valid.

## Why this dependency is needed

The parent module `EntropyFluctuation.ConditionalTraceMass` uses the actual
proved partial-trace data-processing theorem
`SSAPosDef.quantumRelativeEntropy_traceC_le`, the unnormalized Klein inequality
`re_trace_sub_re_trace_le_quantumRelativeEntropy`, and the positive-definite
Kronecker logarithm identity `Matrix.log_kronecker`. Its proof applies data
processing to the unnormalized exponential conditional reference, cancels the
relative-entropy trace pairings, and then applies Klein. The trace bound is
not postulated as an additional hypothesis.

The analytic dependency chain includes the proved Lieb concavity and relative
entropy convexity results. No lecture-note PDFs or other non-code reference
materials from the upstream repository are included in this source subset.

## Verification status

Development checks compiled all 49 upstream source modules and the local
aggregator with Lean `v4.33.1` and the pinned Mathlib revision. The parent
module `EntropyFluctuation.ConditionalTraceMass` also compiled with
`autoImplicit=false`, `maxSynthPendingDepth=3`, and `warningAsError=true`.
Its trace-mass theorem assumes only positive definiteness and unit trace of
the actual tripartite matrix.

The nine-declaration recursive axiom audit completed successfully: the
three parent trace-mass declarations and the six imported analytic
endpoints all depend only on `propext`, `Classical.choice`, and
`Quot.sound`. No `sorryAx` or added mathematical axiom occurs in those
transitive proof dependencies. The development transcript is retained at
`results/trace-mass-axiom-audit.txt` in the parent research directory.

Release verification is recorded by the parent project's source-rebuild
and recursive-audit receipts, including the final modified-file notices. `upstream-sources.json`
records the original and ported SHA-256 hashes of all 49 upstream files.
`compatibility.patch` records the complete source changes against the
stated upstream snapshot. No theorem has been replaced by an assumption.
