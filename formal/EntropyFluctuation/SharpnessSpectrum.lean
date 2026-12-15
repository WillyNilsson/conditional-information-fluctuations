module

public import EntropyFluctuation.SharpnessMatrix
public import EntropyFluctuation.EigenvalueBounds

@[expose] public section

namespace EntropyFluctuation.Sharpness
open Matrix Finset ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

theorem state_spectrum (r : ℝ) (k : ℕ) :
    spectrum ℝ (state r k) = Set.range (fun z : ABC (k+1) 1 (k+1) =>
      finProbability r k z.1 z.2.2) := spectrum_real_diagonal _

theorem state_leastEigenvalue (r : ℝ) (k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) :
    Quantum.leastEigenvalue (state_posDef r k (lt_of_lt_of_le zero_lt_one hr)) =
      1/normalizer r k := by
  let hρ := state_posDef r k (lt_of_lt_of_le zero_lt_one hr)
  have hrange := hρ.isHermitian.spectrum_real_eq_range_eigenvalues
  rw [state_spectrum] at hrange
  apply le_antisymm
  · have hm : 1/normalizer r k ∈ Set.range hρ.isHermitian.eigenvalues := by
      rw [← hrange]
      refine ⟨(0,0,(⟨0,hk⟩ : Fin k).succ), ?_⟩
      simp [finProbability, finSuccEquiv_zero, probability, entry]
    obtain ⟨i,hi⟩ := hm
    rw [← hi]
    exact Quantum.leastEigenvalue_le hρ i
  · apply Finset.le_inf'
    intro i _
    have he : hρ.isHermitian.eigenvalues i ∈ Set.range (fun z : ABC (k+1) 1 (k+1) =>
        finProbability r k z.1 z.2.2) := by
      rw [hrange]
      exact ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := he
    rw [← hz]
    exact (probability_bounds r k hr _ _).1

theorem state_greatestEigenvalue (r : ℝ) (k : ℕ) (hr : 1 ≤ r) :
    Quantum.greatestEigenvalue (state_posDef r k (lt_of_lt_of_le zero_lt_one hr)) =
      r/normalizer r k := by
  let hρ := state_posDef r k (lt_of_lt_of_le zero_lt_one hr)
  have hrange := hρ.isHermitian.spectrum_real_eq_range_eigenvalues
  rw [state_spectrum] at hrange
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    have he : hρ.isHermitian.eigenvalues i ∈ Set.range (fun z : ABC (k+1) 1 (k+1) =>
        finProbability r k z.1 z.2.2) := by
      rw [hrange]
      exact ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := he
    rw [← hz]
    exact (probability_bounds r k hr _ _).2
  · have hm : r/normalizer r k ∈ Set.range hρ.isHermitian.eigenvalues := by
      rw [← hrange]
      refine ⟨(0,0,0), ?_⟩
      simp [finProbability, finSuccEquiv_zero, probability, entry]
    obtain ⟨i,hi⟩ := hm
    rw [← hi]
    exact Quantum.le_greatestEigenvalue hρ i

theorem state_logConditionWidth (r : ℝ) (k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) :
    Quantum.logConditionWidth (state_posDef r k (lt_of_lt_of_le zero_lt_one hr)) =
      Real.log r := by
  unfold Quantum.logConditionWidth
  rw [state_leastEigenvalue r k hr hk, state_greatestEigenvalue r k hr,
    extrema_ratio r k (lt_of_lt_of_le zero_lt_one hr)]

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
