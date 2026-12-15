module

public import EntropyFluctuation.ConditionalInformation
public import EntropyFluctuation.ConditionalVectorDefinitions

@[expose] public section

namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]

omit [NeZero dA] [NeZero dB] [NeZero dC] in
theorem conditional_vector_defect_sq {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖vectorAB ρ + vectorBC ρ - vectorB ρ - vectorABC ρ‖^2 = conditionalVariance ρ := by
  rw [conditional_vector_defect]
  have hK : (informationOperator ρ - conditionalInformation ρ •
      (1 : MatABC dA dB dC)).IsHermitian := by
    exact ((show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian).sub
      (conditionalLog_hermitian ρ)).sub
      (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial _)))
  rw [Quantum.action_norm_sq hρ.posSemidef hK]
  exact (conditionalVariance_eq_centered_trace hρ htrace).symm

/-- Quantitative modular rigidity for the genuine entropy deficit. -/
theorem conditional_vector_stability {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖vectorAB ρ + vectorBC ρ - vectorB ρ - vectorABC ρ‖^2 ≤
      Scalar.coefficient (2 * Quantum.logConditionWidth hρ) * conditionalInformation ρ -
        conditionalInformation ρ ^ 2 := by
  rw [conditional_vector_defect_sq hρ htrace]
  exact conditional_variance_spectral hρ htrace

/-- Exact entropy saturation gives the actual vector valuation identity. -/
theorem conditional_vector_exact {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) (hI : conditionalInformation ρ = 0) :
    vectorAB ρ + vectorBC ρ = vectorB ρ + vectorABC ρ := by
  have h := conditional_vector_stability hρ htrace
  rw [hI, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  have hz : vectorAB ρ + vectorBC ρ - vectorB ρ - vectorABC ρ = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (vectorAB ρ + vectorBC ρ - vectorB ρ - vectorABC ρ)]
  exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
