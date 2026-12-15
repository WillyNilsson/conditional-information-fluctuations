# Independent statement to scientific source

Historical source: `48c7d9b547d6457355599e21167b38c0153d98e4`.
All historical theorem bodies are preserved by the initial module/export
port. The actual compiler must confirm all bridge proofs in the new edition.

| Selected `ConditionalFluctuations` theorem | Original endpoint or identity |
| --- | --- |
| `second_moment_bound` | `EntropyFluctuation.ConditionalTraceMass.conditional_second_moment_spectral` |
| `variance_bound` | `EntropyFluctuation.ConditionalTraceMass.conditional_variance_spectral`, after the centered-trace bridge |
| `variance_identity` | `EntropyFluctuation.ConditionalTraceMass.conditionalVariance_eq_centered_trace` and the original variance definition |
| `zero_width` | `EntropyFluctuation.ConditionalTraceMass.conditional_zero_width`, after the centered-trace bridge |
| `second_moment_sharp` | `EntropyFluctuation.Sharpness.exists_quantum_secondMoment_violation` |
| `variance_sharp` | `EntropyFluctuation.Sharpness.exists_quantum_variance_violation`, after the centered-trace bridge |

The Solution duplicates the readable Challenge definitions in a separate
module environment; it never imports Challenge. Comparator is configured
to compare fourteen definition bodies as well as the six theorem types.
Tuple indices, state matrices, partial traces and tensor lifts are the same
finite constructions as in `ConditionalDefinitions.lean`. The information
operator, first moment and second moment reduce definitionally to
`ConditionalBounds.lean`. The eigenvalue width reduces to
`EigenvalueBounds.lean`. Explicit `rfl` bridge declarations expose those
correspondences.

The coefficient has a direct closed formula in Challenge. Its Solution
bridge uses `Scalar.coefficient_zero` and `Scalar.coefficient_formula` from
`SharpScalar.lean`, including the zero endpoint. The variance is defined
directly as `Re Tr[rho (K-I 1)^2]`; its bridge uses the proved trace-one
centered-trace identity. No trace-mass, commuting-marginal, covariance or
desired-bound assumption is introduced.

The hypotheses remain positive definiteness, trace one, and positive finite
subsystem dimensions. The two sharpness endpoints retain every `b>0`, every
real `c<kappa(2b)`, genuine matrices of dimensions `(k+1,1,k+1)`, exact width
equality, and strict violation. These are dimension-uniform inequalities
with dimension-dependent optimality witnesses. They do not assert an
optimal witness in a single fixed dimension.

The initial [statement review](semantic-review.json) is hash-pinned and
explicitly bounded. It is not a replacement for new-version compilation,
actual recursive axiom closure, fresh replay or official full preflight.
