module

public import EntropyFluctuation.InformationGeometry
public import EntropyFluctuation.EigenvalueBounds
public import EntropyFluctuation.Popoviciu
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

@[expose] public section

/-! Spectral width controls the norm of the actual centered information vector. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The state-weighted self-information fluctuation vector. -/
def selfInformationVector (ρ : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  hsVector (centeredSelfInformation ρ (-(ρ*CFC.log ρ).trace.re) * CFC.sqrt ρ)

/-- The actual norm equals the finite spectral variance used in Popoviciu. -/
theorem selfInformationVector_norm_sq {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖selfInformationVector ρ‖^2 = variance (CFC.log ρ) 0 := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  have hv := variance_eq_centered_trace (CFC.log ρ) (0 : Matrix n n ℂ) ht
  have hm : mean (CFC.log ρ) 0 = (ρ*CFC.log ρ).trace.re := by simp [mean, he]
  rw [hm, he, sub_zero] at hv
  rw [selfInformationVector, action_norm_sq hρ.posSemidef (centeredSelfInformation_hermitian _ _)]
  rw [hv]
  have hs : centeredSelfInformation ρ (-(ρ*CFC.log ρ).trace.re) =
      -(CFC.log ρ - (ρ*CFC.log ρ).trace.re • (1 : Matrix n n ℂ)) := by
    simp only [centeredSelfInformation, neg_smul]
    abel
  rw [hs, neg_sq]

/-- The entropy fluctuation norm is at most half the log spectral width. -/
theorem selfInformationVector_norm_le {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M)
    (hlower : algebraMap ℝ (Matrix n n ℂ) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    ‖selfInformationVector ρ‖ ≤ (Real.log M - Real.log m) / 2 := by
  let hH : (CFC.log ρ).IsHermitian := IsSelfAdjoint.log.isHermitian
  let hZ : (0 : Matrix n n ℂ).IsHermitian := Matrix.isHermitian_zero
  have hz : hZ.eigenvalues = 0 := hZ.eigenvalues_eq_zero_iff.mpr rfl
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  have hlo := CFC.log_le_log hlower (isStrictlyPositive_algebraMap hm)
  have hhi := CFC.log_le_log hupper hρ.isStrictlyPositive
  rw [CFC.log_algebraMap] at hlo hhi
  have hlo' := (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hlo
  have hhi' := (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp hhi
  apply SpectralWidth.norm_le_half_width
    (spectralWeight hH hZ) (spectralValue hH hZ) (Real.log m) (Real.log M)
    (selfInformationVector ρ) (spectralWeight_nonneg hH hZ)
    ((spectralWeight_sum hH hZ).trans ht) (Real.log_le_log hm hmM)
  · intro ij
    simpa [spectralValue, hz] using hlo' _ (hH.eigenvalues_mem_spectrum_real ij.1)
  · intro ij
    simpa [spectralValue, hz] using hhi' _ (hH.eigenvalues_mem_spectrum_real ij.1)
  · rw [selfInformationVector_norm_sq hρ htrace,
      Scalar.variance_identity _ _ ((spectralWeight_sum hH hZ).trans ht),
      spectral_second_moment hH hZ, spectral_first_moment hH hZ]
    rfl

/-- The intrinsic state version has no externally supplied spectral bounds. -/
theorem selfInformationVector_norm_le_condition [Nonempty n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖selfInformationVector ρ‖ ≤ logConditionWidth hρ / 2 := by
  rw [logConditionWidth_eq]
  exact selfInformationVector_norm_le hρ htrace (leastEigenvalue_pos hρ)
    (leastEigenvalue_le_greatest hρ) (leastEigenvalue_algebraMap_le hρ)
    (le_greatestEigenvalue_algebraMap hρ)

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
