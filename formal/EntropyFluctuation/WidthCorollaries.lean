module

public import EntropyFluctuation.ConditionalInformation
public import EntropyFluctuation.ScalarMonotonicity

@[expose] public section

/-! The optimal coefficients also apply when the spectral width is bounded
by a prescribed resource budget, as stated in the manuscript. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]

theorem conditional_second_moment_of_width_le {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) {b : ℝ}
    (hb : Quantum.logConditionWidth hρ ≤ b) :
    conditionalSecondMoment ρ ≤ Scalar.coefficient (2*b)*conditionalInformation ρ := by
  exact (conditional_second_moment_spectral hρ htrace).trans
    (mul_le_mul_of_nonneg_right
      (Scalar.coefficient_monotone (by linarith))
      (conditionalInformation_nonneg hρ htrace))

theorem conditional_variance_of_width_le {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) {b : ℝ}
    (hb : Quantum.logConditionWidth hρ ≤ b) :
    conditionalVariance ρ ≤ Scalar.coefficient (2*b)*conditionalInformation ρ -
      conditionalInformation ρ^2 :=
  sub_le_sub_right (conditional_second_moment_of_width_le hρ htrace hb) _

theorem conditional_petz_moment_of_width_le {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) {b : ℝ}
    (hb : Quantum.logConditionWidth hρ ≤ b) (t : ℝ) (ht : 0 ≤ t) :
    (ρ^(1+t)*(conditionalReference ρ)^(-t)).trace.re ≤
      1+Scalar.exponentialCoefficient t (2*b)*conditionalInformation ρ := by
  exact (conditional_petz_moment_spectral hρ htrace t ht).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Scalar.exponentialCoefficient_monotone t ht (by linarith))
      (conditionalInformation_nonneg hρ htrace)))

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
