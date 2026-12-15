module

public import EntropyFluctuation.CanonicalCutGeometry
public import EntropyFluctuation.TripleStability

@[expose] public section

/-! Entropy-fluctuation stability for every pair of actual subsystems of
one finite tensor-product state. The retained union state and all four
marginals are constructed canonically; no consistency assumptions remain. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]
variable [∀ i, Nonempty (D i)]

/-- Strong subadditivity for the actual canonical entropy field. -/
theorem cut_deficit_nonneg (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    0 ≤ cutDeficit D ρ p q := by
  rw [entropy_deficit_eq D p q hρ.isHermitian]
  exact triple_deficit_nonneg (reduce_posDef _ hρ) ((reduce_trace _ ρ).trans htrace)

/-- Sharp centered modular stability for actual arbitrary cuts. The
complement dimension cancels in the logarithmic spectral width. -/
theorem cut_conditional_stability (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (Matrix (∀ i, D i) (∀ i, D i) ℂ) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (Matrix (∀ i, D i) (∀ i, D i) ℂ) M) :
    ‖cutVector D ρ p + cutVector D ρ q - cutVector D ρ (fun i => p i ∧ q i) -
      cutVector D ρ (fun i => p i ∨ q i)‖^2 ≤
    Scalar.coefficient (2*(Real.log M-Real.log m))*cutDeficit D ρ p q -
      (cutDeficit D ρ p q)^2 := by
  let e := unionFactor D p q
  have ho : 0 < (Fintype.card (RegionO D p q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hlo := reduce_mono e hlower
  have hhi := reduce_mono e hupper
  rw [reduce_algebraMap] at hlo hhi
  have hs := triple_conditional_stability (reduce_posDef e hρ)
    ((reduce_trace e ρ).trans htrace) (mul_pos ho hm) (mul_pos ho hM)
    (by convert hlo) (by convert hhi)
  rw [Real.log_mul ho.ne' hM.ne', Real.log_mul ho.ne' hm.ne'] at hs
  have hc : 2 * (Real.log (Fintype.card (RegionO D p q) : ℝ) + Real.log M -
      (Real.log (Fintype.card (RegionO D p q) : ℝ) + Real.log m)) =
      2 * (Real.log M - Real.log m) := by ring
  rw [hc] at hs
  rw [vector_defect_norm_eq D p q hρ.posSemidef, entropy_deficit_eq D p q hρ.isHermitian]
  exact hs

/-- The intrinsic global condition width supplies the sharp coefficient
simultaneously for all pairs of canonical subsystem vectors. -/
theorem cut_condition_stability (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖cutVector D ρ p + cutVector D ρ q - cutVector D ρ (fun i => p i ∧ q i) -
      cutVector D ρ (fun i => p i ∨ q i)‖^2 ≤
    Scalar.coefficient (2*Quantum.logConditionWidth hρ)*cutDeficit D ρ p q -
      (cutDeficit D ρ p q)^2 := by
  rw [Quantum.logConditionWidth_eq]
  exact cut_conditional_stability D p q hρ htrace
    (Quantum.leastEigenvalue_pos hρ) (Quantum.greatestEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_algebraMap_le hρ) (Quantum.le_greatestEigenvalue_algebraMap hρ)

/-- Actual subsystem vector norms share the same global spectral-width
bound, including empty subsystems. -/
theorem cut_vector_norm_le (p : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖cutVector D ρ p‖ ≤ Quantum.logConditionWidth hρ / 2 :=
  subsystemInformationVector_norm_le_condition (splitIndex D p) hρ htrace

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
