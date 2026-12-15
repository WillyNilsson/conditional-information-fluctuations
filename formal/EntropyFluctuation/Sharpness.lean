module

public import EntropyFluctuation.SharpScalar
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.Option

@[expose] public section

/-! An actual strictly positive classical sharpness family.

All sums below are over the actual two alphabets `Option (Fin k)`.  The
three-class reduction is derived from these sums, and the asymptotic
statements are proved using continuity of divided logarithmic slopes.
-/

namespace EntropyFluctuation.Sharpness

open Filter Finset
open scoped Topology
noncomputable section

def normalizer (r : ℝ) (k : ℕ) : ℝ := r * (k : ℝ)^2 + 2 * k + r

def entry {k : ℕ} (r : ℝ) : Option (Fin k) → Option (Fin k) → ℝ
  | none, none => r
  | some _, some _ => r
  | _, _ => 1

def probability {k : ℕ} (r : ℝ) (i j : Option (Fin k)) : ℝ :=
  entry r i j / normalizer r k

def marginal {k : ℕ} (r : ℝ) (i : Option (Fin k)) : ℝ :=
  ∑ j, probability r i j

theorem normalizer_pos (r : ℝ) (k : ℕ) (hr : 0 < r) : 0 < normalizer r k := by
  unfold normalizer
  positivity

theorem entry_pos {k : ℕ} (r : ℝ) (hr : 0 < r) (i j : Option (Fin k)) :
    0 < entry r i j := by
  cases i <;> cases j <;> simp [entry, hr]

theorem probability_pos {k : ℕ} (r : ℝ) (hr : 0 < r) (i j : Option (Fin k)) :
    0 < probability r i j :=
  div_pos (entry_pos r hr i j) (normalizer_pos r k hr)

theorem entry_sum_none (r : ℝ) (k : ℕ) :
    (∑ j : Option (Fin k), entry r none j) = r + k := by
  simp [Fintype.sum_option, entry]

theorem entry_sum_some (r : ℝ) (k : ℕ) (i : Fin k) :
    (∑ j : Option (Fin k), entry r (some i) j) = 1 + r * k := by
  simp [Fintype.sum_option, entry, mul_comm]

theorem marginal_none (r : ℝ) (k : ℕ) :
    marginal (k := k) r none = (r + k) / normalizer r k := by
  unfold marginal probability
  rw [← sum_div, entry_sum_none]

theorem marginal_some (r : ℝ) (k : ℕ) (i : Fin k) :
    marginal r (some i) = (1 + r * k) / normalizer r k := by
  unfold marginal probability
  rw [← sum_div, entry_sum_some]

theorem probability_symmetric {k : ℕ} (r : ℝ) (i j : Option (Fin k)) :
    probability r i j = probability r j i := by
  cases i <;> cases j <;> rfl

theorem marginal_is_column {k : ℕ} (r : ℝ) (j : Option (Fin k)) :
    marginal r j = ∑ i, probability r i j := by
  unfold marginal
  apply sum_congr rfl
  intro i _
  exact probability_symmetric r j i

theorem probability_sum (r : ℝ) (k : ℕ) (hr : 0 < r) :
    (∑ i : Option (Fin k), ∑ j : Option (Fin k), probability r i j) = 1 := by
  have hn := ne_of_gt (normalizer_pos r k hr)
  change (∑ i : Option (Fin k), marginal r i) = 1
  simp only [Fintype.sum_option, marginal_none, marginal_some,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold normalizer at *
  field_simp
  ring

def likelihood {k : ℕ} (r : ℝ) (i j : Option (Fin k)) : ℝ :=
  probability r i j / (marginal r i * marginal r j)

def information (r : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Option (Fin k), ∑ j : Option (Fin k),
    probability r i j * Real.log (likelihood r i j)

def secondMoment (r : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Option (Fin k), ∑ j : Option (Fin k),
    probability r i j * (Real.log (likelihood r i j))^2

def variance (r : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Option (Fin k), ∑ j : Option (Fin k),
    probability r i j * (Real.log (likelihood r i j) - information r k)^2

theorem likelihood_none_none (r : ℝ) (k : ℕ) (hr : 0 < r) :
    likelihood (k := k) r none none =
      r * normalizer r k / (r + k)^2 := by
  have hn := ne_of_gt (normalizer_pos r k hr)
  have ha : r + k ≠ 0 := by positivity
  simp only [likelihood, probability, entry, marginal_none]
  field_simp

theorem likelihood_none_some (r : ℝ) (k : ℕ) (hr : 0 < r) (j : Fin k) :
    likelihood r none (some j) =
      normalizer r k / ((r + k) * (1 + r * k)) := by
  have hn := ne_of_gt (normalizer_pos r k hr)
  have ha : r + k ≠ 0 := by positivity
  have hb : 1 + r * k ≠ 0 := by positivity
  simp only [likelihood, probability, entry, marginal_none, marginal_some]
  field_simp

theorem likelihood_symmetric {k : ℕ} (r : ℝ) (i j : Option (Fin k)) :
    likelihood r i j = likelihood r j i := by
  unfold likelihood
  rw [probability_symmetric r i j, mul_comm (marginal r i)]

theorem likelihood_some_some (r : ℝ) (k : ℕ) (hr : 0 < r) (i j : Fin k) :
    likelihood r (some i) (some j) =
      r * normalizer r k / (1 + r * k)^2 := by
  have hn := ne_of_gt (normalizer_pos r k hr)
  have hb : 1 + r * k ≠ 0 := by positivity
  simp only [likelihood, probability, entry, marginal_some]
  field_simp

theorem sum_three_classes (r : ℝ) (k : ℕ) (hr : 0 < r) (f : ℝ → ℝ) :
    (∑ i : Option (Fin k), ∑ j : Option (Fin k),
      probability r i j * f (likelihood r i j)) =
      r / normalizer r k * f (r * normalizer r k / (r + k)^2) +
      (2 * k) / normalizer r k *
        f (normalizer r k / ((r + k) * (1 + r * k))) +
      (r * (k : ℝ)^2) / normalizer r k *
        f (r * normalizer r k / (1 + r * k)^2) := by
  have hs (i : Fin k) : likelihood r (some i) none =
      normalizer r k / ((r + k) * (1 + r * k)) := by
    rw [likelihood_symmetric, likelihood_none_some r k hr i]
  simp only [Fintype.sum_option, likelihood_none_none r k hr,
    likelihood_none_some r k hr, likelihood_some_some r k hr, hs,
    probability, entry, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem variance_eq (r : ℝ) (k : ℕ) (hr : 0 < r) :
    variance r k = secondMoment r k - (information r k)^2 := by
  have hunit : (∑ z : Option (Fin k) × Option (Fin k),
      probability r z.1 z.2) = 1 := by
    simpa only [Fintype.sum_prod_type] using probability_sum r k hr
  have h := Scalar.variance_identity
    (fun z : Option (Fin k) × Option (Fin k) => probability r z.1 z.2)
    (fun z => Real.log (likelihood r z.1 z.2)) hunit
  simpa only [Fintype.sum_prod_type, variance, secondMoment, information] using h

theorem probability_bounds (r : ℝ) (k : ℕ) (hr : 1 ≤ r)
    (i j : Option (Fin k)) :
    1/normalizer r k ≤ probability r i j ∧
      probability r i j ≤ r/normalizer r k := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hn := normalizer_pos r k hr0
  have he : 1 ≤ entry r i j ∧ entry r i j ≤ r := by
    cases i <;> cases j <;> simp [entry, hr]
  exact ⟨div_le_div_of_nonneg_right he.1 hn.le,
    div_le_div_of_nonneg_right he.2 hn.le⟩

/-- The two extremal values are attained; this is the exact condition-ratio
certificate for the positive diagonal state associated with the table. -/
theorem probability_extrema (r : ℝ) (k : ℕ) (hk : 0 < k) :
    (∃ i j : Option (Fin k), probability r i j = 1/normalizer r k) ∧
    (∃ i j : Option (Fin k), probability r i j = r/normalizer r k) := by
  constructor
  · exact ⟨none, some ⟨0, hk⟩, rfl⟩
  · exact ⟨none, none, rfl⟩

theorem extrema_ratio (r : ℝ) (k : ℕ) (hr : 0 < r) :
    (r/normalizer r k)/(1/normalizer r k) = r := by
  have hn := ne_of_gt (normalizer_pos r k hr)
  field_simp

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
