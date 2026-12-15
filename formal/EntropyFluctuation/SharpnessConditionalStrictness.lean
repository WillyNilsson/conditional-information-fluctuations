module

public import EntropyFluctuation.ConditionalInformation
public import EntropyFluctuation.SharpnessStrictness

@[expose] public section

namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]

/-- Positive conditional information makes the sharp finite-dimensional
second-moment bound strict.  The optimal constant is a supremum. -/
theorem conditional_second_moment_spectral_strict {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (hmean : 0 < conditionalInformation ρ) :
    conditionalSecondMoment ρ <
      Scalar.coefficient (2 * Quantum.logConditionWidth hρ) * conditionalInformation ρ := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have htρ : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he,htrace]; rfl
  have hu := conditional_spectral_upper hρ
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)
  rw [← Quantum.logConditionWidth_eq] at hu
  have hs := Quantum.spectral_second_moment_bound_strict
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian)
    (conditionalLog_hermitian ρ) (2 * Quantum.logConditionWidth hρ)
    (mul_nonneg (by norm_num) (Quantum.logConditionWidth_nonneg hρ)) htρ
    (conditionalReference_trace_le_one hρ htrace) hu
    (by simpa only [Quantum.mean,he,conditionalInformation,informationOperator] using hmean)
  simpa only [he,Quantum.mean,conditionalSecondMoment,conditionalInformation,informationOperator] using hs

theorem conditional_variance_spectral_strict {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (hmean : 0 < conditionalInformation ρ) :
    conditionalVariance ρ <
      Scalar.coefficient (2 * Quantum.logConditionWidth hρ) * conditionalInformation ρ -
        conditionalInformation ρ^2 :=
  sub_lt_sub_right (conditional_second_moment_spectral_strict hρ htrace hmean) _

/-- The positive-order Petz bound is also strict whenever I is positive. -/
theorem conditional_petz_moment_spectral_strict {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (t : ℝ) (ht : 0 < t)
    (hmean : 0 < conditionalInformation ρ) :
    (ρ^(1+t) * (conditionalReference ρ)^(-t)).trace.re <
      1 + Scalar.exponentialCoefficient t (2 * Quantum.logConditionWidth hρ) *
        conditionalInformation ρ := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have htρ : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he,htrace]; rfl
  have hu := conditional_spectral_upper hρ
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)
  rw [← Quantum.logConditionWidth_eq] at hu
  have hs := Quantum.spectral_petz_moment_bound_strict
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian)
    (conditionalLog_hermitian ρ) t (2 * Quantum.logConditionWidth hρ) ht
    (mul_nonneg (by norm_num) (Quantum.logConditionWidth_nonneg hρ)) htρ
    (conditionalReference_trace_le_one hρ htrace) hu
    (by simpa only [Quantum.mean,he,conditionalInformation,informationOperator] using hmean)
  simpa only [he,Quantum.mean,conditionalReference,conditionalInformation,informationOperator] using hs

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
