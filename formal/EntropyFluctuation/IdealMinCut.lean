module

public import EntropyFluctuation.LatticeStability
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Weighted finite ideals reduce exactly to a directed s-t cut problem.
The cut is encoded by its source-side helper set. Terminal arcs carry the
positive/negative weights; each violated downward implication carries one
finite penalty larger than the total absolute weight. -/
namespace EntropyFluctuation.IdealMinCut
open Finset
open scoped Classical
noncomputable section

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The order arcs crossing from the selected side to its complement. -/
def violations (S : Finset P) : Finset (P × P) :=
  univ.filter (fun pq => pq.1 ∈ S ∧ pq.2 ≤ pq.1 ∧ pq.2 ∉ S)

/-- Total magnitude of all signed vertex weights. -/
def totalAbsoluteWeight (w : P → ℝ) : ℝ := ∑ p, |w p|

/-- Fixed source-edge offset in the cut/ideal identity. -/
def negativeMass (w : P → ℝ) : ℝ := ∑ p, max (-w p) 0

/-- Sum of capacities of crossed terminal arcs: source→p has capacity
max(-w p,0), and p→sink has capacity max(w p,0). -/
def terminalCost (w : P → ℝ) (S : Finset P) : ℝ :=
  ∑ p, if p ∈ S then max (w p) 0 else max (-w p) 0

/-- The actual directed-cut capacity written as its terminal and order-arc
sums. Each arc p→q with q≤p has capacity M; loops never cross a cut. -/
def cutCapacity (w : P → ℝ) (M : ℝ) (S : Finset P) : ℝ :=
  terminalCost w S + M * (violations S).card

/-- Zero crossing order arcs is exactly the lower-ideal condition. -/
theorem violations_zero_iff (S : Finset P) :
    (violations S).card = 0 ↔ IsLowerSet (S : Set P) := by
  rw [card_eq_zero, violations, filter_eq_empty_iff]
  constructor
  · intro h a b hab hb
    by_contra ha
    exact h (x := (a, b)) (mem_univ _) ⟨hb, hab, ha⟩
  · intro h pq _ hpq
    exact hpq.2.2 (h hpq.2.1 hpq.1)

omit [PartialOrder P] in
/-- Terminal costs differ from signed ideal weight by one fixed constant. -/
theorem terminalCost_eq (w : P → ℝ) (S : Finset P) :
    terminalCost w S = negativeMass w + ∑ p ∈ S, w p := by
  have hpoint (p : P) : (if p ∈ S then max (w p) 0 else max (-w p) 0) =
      max (-w p) 0 + if p ∈ S then w p else 0 := by
    by_cases hp : p ∈ S
    · simp only [ite_eq_left hp]
      by_cases hw : 0 ≤ w p
      · rw [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
        ring
      · rw [max_eq_right (le_of_not_ge hw), max_eq_left (neg_nonneg.mpr (le_of_not_ge hw))]
        ring
    · simp only [ite_eq_right hp, add_zero]
  unfold terminalCost negativeMass
  simp_rw [hpoint]
  rw [sum_add_distrib, ← sum_filter]
  simp

omit [PartialOrder P] in
/-- All terminal capacities are nonnegative. -/
theorem terminalCost_nonneg (w : P → ℝ) (S : Finset P) : 0 ≤ terminalCost w S := by
  apply sum_nonneg
  intro p _
  split_ifs <;> exact le_max_right _ _

omit [PartialOrder P] in
/-- The fixed source-edge offset is bounded by the total absolute weight. -/
theorem negativeMass_le_totalAbsoluteWeight (w : P → ℝ) :
    negativeMass w ≤ totalAbsoluteWeight w := by
  apply sum_le_sum
  intro p _
  exact max_le (neg_le_abs _) (abs_nonneg _)

omit [PartialOrder P] in
/-- The penalty threshold is a concrete nonnegative finite quantity. -/
theorem totalAbsoluteWeight_nonneg (w : P → ℝ) : 0 ≤ totalAbsoluteWeight w :=
  sum_nonneg (fun _ _ => abs_nonneg _)

/-- For an ideal, the directed-cut capacity is exactly constant plus weight. -/
theorem cutCapacity_ideal (w : P → ℝ) (M : ℝ) (S : Finset P)
    (hS : IsLowerSet (S : Set P)) :
    cutCapacity w M S = negativeMass w + ∑ p ∈ S, w p := by
  rw [cutCapacity, (violations_zero_iff S).mpr hS, Nat.cast_zero, mul_zero, add_zero,
    terminalCost_eq]

/-- A nonideal cut pays at least one full implication penalty. -/
theorem nonideal_cost_ge_penalty (w : P → ℝ) (M : ℝ) (hM : 0 ≤ M) (S : Finset P)
    (hS : ¬IsLowerSet (S : Set P)) :
    M ≤ cutCapacity w M S := by
  have hn : (violations S).card ≠ 0 := fun h => hS ((violations_zero_iff S).mp h)
  have hc : (1 : ℝ) ≤ (violations S).card := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hp := mul_le_mul_of_nonneg_left hc hM
  have ht := terminalCost_nonneg w S
  unfold cutCapacity
  nlinarith

/-- Any cut no worse than the empty cut is automatically an ideal when M
exceeds the total absolute weight. In particular every global minimum is. -/
theorem minimum_cut_is_ideal (w : P → ℝ) (M : ℝ)
    (hM : totalAbsoluteWeight w < M) (S : Finset P)
    (hmin : cutCapacity w M S ≤ cutCapacity w M ∅) :
    IsLowerSet (S : Set P) := by
  by_contra hS
  have hM0 : 0 ≤ M := (totalAbsoluteWeight_nonneg w).trans hM.le
  have hp := nonideal_cost_ge_penalty w M hM0 S hS
  have he : cutCapacity w M ∅ = negativeMass w := by
    rw [cutCapacity_ideal w M ∅ (by simpa using (isLowerSet_empty : IsLowerSet (∅ : Set P)))]
    simp
  rw [he] at hmin
  have hoffset := negativeMass_le_totalAbsoluteWeight w
  linarith

/-- Exact optimization equivalence: an ideal minimizes its signed weight
if and only if its source-side set is a minimum directed cut. -/
theorem ideal_minimizes_iff_cut_minimizes (w : P → ℝ) (M : ℝ)
    (hM : totalAbsoluteWeight w < M) (S : Finset P)
    (hS : IsLowerSet (S : Set P)) :
    (∀ T : Finset P, IsLowerSet (T : Set P) → (∑ p ∈ S, w p) ≤ ∑ p ∈ T, w p) ↔
      ∀ T : Finset P, cutCapacity w M S ≤ cutCapacity w M T := by
  constructor
  · intro hmin T
    by_cases hT : IsLowerSet (T : Set P)
    · rw [cutCapacity_ideal w M S hS, cutCapacity_ideal w M T hT]
      linarith [hmin T hT]
    · have hM0 : 0 ≤ M := (totalAbsoluteWeight_nonneg w).trans hM.le
      have hp := nonideal_cost_ge_penalty w M hM0 T hT
      have hzero := hmin ∅ (by simpa using (isLowerSet_empty : IsLowerSet (∅ : Set P)))
      simp only [sum_empty] at hzero
      rw [cutCapacity_ideal w M S hS]
      have hoffset := negativeMass_le_totalAbsoluteWeight w
      linarith
  · intro hmin T hT
    have h := hmin T
    rw [cutCapacity_ideal w M S hS, cutCapacity_ideal w M T hT] at h
    linarith

/-- The finite cut problem has an attained optimum, and every such optimum
solves the weighted ideal problem. No infinite-capacity edge is needed. -/
theorem exists_minimum_cut_ideal (w : P → ℝ) (M : ℝ)
    (hM : totalAbsoluteWeight w < M) :
    ∃ S : Finset P, IsLowerSet (S : Set P) ∧
      (∀ T : Finset P, cutCapacity w M S ≤ cutCapacity w M T) ∧
      (∀ T : Finset P, IsLowerSet (T : Set P) → (∑ p ∈ S, w p) ≤ ∑ p ∈ T, w p) := by
  obtain ⟨S, _, hS⟩ := Finset.exists_min_image (univ : Finset (Finset P))
    (cutCapacity w M) univ_nonempty
  have hmin (T : Finset P) : cutCapacity w M S ≤ cutCapacity w M T := hS T (mem_univ _)
  have hside := minimum_cut_is_ideal w M hM S (hmin ∅)
  exact ⟨S, hside, hmin, (ideal_minimizes_iff_cut_minimizes w M hM S hside).mpr hmin⟩

end
end EntropyFluctuation.IdealMinCut

end -- Palomar public export section
