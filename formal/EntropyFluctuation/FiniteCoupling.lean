module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! The deterministic event inclusions behind shifted Gaussian-minimum
comparisons, proved for an arbitrary finite measure and arbitrary coupled
real-valued families. The Gaussian tail premise is supplied separately by
GaussianCoupling's actual Chernoff and union-bound proof. -/
namespace EntropyFluctuation.Coupling
open MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The event that every coordinate exceeds r; for a finite nonempty family
this is exactly the event that the family minimum exceeds r. -/
def minimumEvent (X : ι → Ω → ℝ) (r : ℝ) : Set Ω := {ω | ∀ i, r ≤ X i ω}

/-- A common probability bound on the coupling error gives both shifted
minimum-event inequalities, including atoms at the threshold. -/
theorem shifted_minimum_comparison (X Y : ι → Ω → ℝ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (α t r : ℝ)
    (hbad : μ.real {ω | ∃ i, t < |X i ω - Y i ω|} ≤ α) :
    μ.real (minimumEvent Y (r + t)) - α ≤ μ.real (minimumEvent X r) ∧
      μ.real (minimumEvent X r) ≤ μ.real (minimumEvent Y (r - t)) + α := by
  let bad : Set Ω := {ω | ∃ i, t < |X i ω - Y i ω|}
  have hgood (ω : Ω) (hω : ω ∉ bad) (i : ι) : |X i ω - Y i ω| ≤ t :=
    le_of_not_gt (fun h => hω ⟨i, h⟩)
  have hl : minimumEvent Y (r + t) ⊆ minimumEvent X r ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · left
      intro i
      have ha := (abs_le.mp (hgood ω hb i)).1
      have hy := hω i
      linarith
  have hu : minimumEvent X r ⊆ minimumEvent Y (r - t) ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · left
      intro i
      have ha := (abs_le.mp (hgood ω hb i)).2
      have hx := hω i
      linarith
  have hleft := (measureReal_mono (μ := μ) hl).trans (measureReal_union_le _ _)
  have hright := (measureReal_mono (μ := μ) hu).trans (measureReal_union_le _ _)
  constructor <;> change μ.real bad ≤ α at hbad <;> linarith

/-- Explicit simultaneous-coupling threshold. -/
noncomputable def threshold (N : ℕ) (σ α : ℝ) : ℝ := σ * Real.sqrt (2 * Real.log (2 * N / α))

theorem threshold_nonneg (N : ℕ) (σ α : ℝ) (hσ : 0 ≤ σ) :
    0 ≤ threshold N σ α := mul_nonneg hσ (Real.sqrt_nonneg _)

theorem threshold_tail_identity (N : ℕ) (hN : 0 < N)
    (σ α : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hα1 : α < 1) :
    (N : ℝ) * (2 * Real.exp (-(threshold N σ α) ^ 2 / (2 * σ ^ 2))) = α := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.mpr hN)
  have harg : 0 < 2 * N / α := by positivity
  have hlog : 0 ≤ 2 * Real.log (2 * N / α) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    apply (le_div_iff₀ hα).mpr
    nlinarith
  have he : -(threshold N σ α) ^ 2 / (2 * σ ^ 2) = -Real.log (2 * N / α) := by
    rw [threshold, mul_pow, Real.sq_sqrt hlog]
    field_simp
  rw [he, Real.exp_neg, Real.exp_log harg]
  field_simp

end EntropyFluctuation.Coupling

end -- Palomar public export section
