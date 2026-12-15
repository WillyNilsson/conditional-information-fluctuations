module

public import EntropyFluctuation.ConditionalBounds
public import EntropyFluctuation.ConditionalTraceMass
public import EntropyFluctuation.EigenvalueBounds
public import EntropyFluctuation.HilbertSchmidt

@[expose] public section

/-! Complete faithful-state conditional-information theorem. The hypotheses
are positivity and normalization of the original matrix. All partial traces,
reference mass, spectra and scalar comparisons are connected below. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]

omit [NeZero dB] in
/-- Sharp upper bound with an arbitrary faithful spectral sandwich. -/
theorem conditional_second_moment_bound {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (MatABC dA dB dC) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (MatABC dA dB dC) M) :
    conditionalSecondMoment ρ ≤
      Scalar.coefficient (2 * (Real.log M - Real.log m)) * conditionalInformation ρ := by
  have hz := conditionalReference_trace_le_one hρ htrace
  calc
    _ ≤ Scalar.coefficient (2 * (Real.log M - Real.log m)) *
        (conditionalInformation ρ + (conditionalReference ρ).trace.re - 1) :=
      conditional_second_moment_with_mass hρ htrace hm hM hlower hupper
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith)
      (Scalar.coefficient_positive _).le

/-- The state-level theorem uses the actual extreme eigenvalues internally. -/
theorem conditional_second_moment_spectral {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    conditionalSecondMoment ρ ≤
      Scalar.coefficient (2 * Quantum.logConditionWidth hρ) * conditionalInformation ρ := by
  rw [Quantum.logConditionWidth_eq]
  exact conditional_second_moment_bound hρ htrace
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)

/-- Nonnegativity of the genuine conditional information follows from the
checked second-moment inequality and positivity of a squared norm. -/
theorem conditionalInformation_nonneg {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) : 0 ≤ conditionalInformation ρ := by
  have hK : (informationOperator ρ).IsHermitian :=
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian).sub
      (conditionalLog_hermitian ρ)
  have hq : 0 ≤ conditionalSecondMoment ρ := by
    have hn := sq_nonneg ‖Quantum.hsVector (informationOperator ρ * CFC.sqrt ρ)‖
    rw [Quantum.action_norm_sq hρ.posSemidef hK] at hn
    exact hn
  exact nonneg_of_mul_nonneg_right
    (hq.trans (conditional_second_moment_spectral hρ htrace)) (Scalar.coefficient_positive _)

/-- The ordinary centered conditional information variance. -/
theorem conditional_variance_spectral {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    conditionalVariance ρ ≤
      Scalar.coefficient (2 * Quantum.logConditionWidth hρ) * conditionalInformation ρ -
        conditionalInformation ρ ^ 2 :=
  sub_le_sub_right (conditional_second_moment_spectral hρ htrace) _

omit [NeZero dA] [NeZero dB] [NeZero dC] in
theorem conditionalVariance_eq_centered_trace {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    conditionalVariance ρ =
      (ρ * (informationOperator ρ - conditionalInformation ρ • (1 : MatABC dA dB dC))^2).trace.re := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  simpa only [Quantum.variance, Quantum.mean, he, conditionalVariance,
    conditionalSecondMoment, conditionalInformation, informationOperator] using
    Quantum.variance_eq_centered_trace (CFC.log ρ) (conditionalLog ρ) ht

/-- All positive Petz likelihood orders for the actual conditional reference. -/
theorem conditional_petz_moment_spectral {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (t : ℝ) (ht : 0 ≤ t) :
    (ρ^(1+t) * (conditionalReference ρ)^(-t)).trace.re ≤
      1 + Scalar.exponentialCoefficient t (2 * Quantum.logConditionWidth hρ) *
        conditionalInformation ρ := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have htρ : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  have hu := conditional_spectral_upper hρ
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)
  rw [← Quantum.logConditionWidth_eq] at hu
  have hs := Quantum.spectral_petz_moment_bound
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian)
    (conditionalLog_hermitian ρ) t (2 * Quantum.logConditionWidth hρ) ht htρ
    (conditionalReference_trace_le_one hρ htrace) hu
  simpa only [he, Quantum.mean, conditionalReference, conditionalInformation,
    informationOperator] using hs

/-- The zero-width endpoint is included without division by zero. -/
theorem conditional_zero_width {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (hb : Quantum.logConditionWidth hρ = 0) :
    conditionalInformation ρ = 0 ∧ conditionalSecondMoment ρ = 0 ∧ conditionalVariance ρ = 0 := by
  let hH : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log.isHermitian
  let hK := conditionalLog_hermitian ρ
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  have hu := conditional_spectral_upper hρ
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)
  rw [← Quantum.logConditionWidth_eq, hb, mul_zero] at hu
  have hs := Scalar.zero_endpoint (Quantum.spectralWeight hH hK)
    (Quantum.spectralValue hH hK) (Quantum.spectralWeight_nonneg hH hK)
    ((Quantum.spectralWeight_sum hH hK).trans ht)
    ((Quantum.spectral_likelihood_normalization hH hK).trans_le
      (conditionalReference_trace_le_one hρ htrace)) (fun ij => hu ij.1 ij.2)
  rw [Quantum.spectral_first_moment hH hK, Quantum.spectral_second_moment hH hK, he] at hs
  change conditionalInformation ρ = 0 ∧ conditionalSecondMoment ρ = 0 at hs
  refine ⟨hs.1, hs.2, ?_⟩
  simp [conditionalVariance, hs.1, hs.2]

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
