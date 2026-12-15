module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Stability of vector-valued valuations on a finite Boolean lattice.
This verifies an actual uniform approximation statement for arbitrary
normed abelian groups. It does not formalize quantum entropy or SSA. -/
namespace NetworkInformation
open Finset

variable {α E : Type*} [DecidableEq α] [NormedAddCommGroup E]

/-- The additive approximation determined by the empty set and singletons. -/
def singletonModel (f : Finset α → E) (s : Finset α) : E :=
  f ∅ + ∑ i ∈ s, (f {i} - f ∅)

/-- An approximate modular identity controls the error of adding one new element. -/
theorem insert_defect (f : Finset α → E) (δ : ℝ)
    (hmod : ∀ s t : Finset α,
      ‖f s + f t - f (s ∪ t) - f (s ∩ t)‖ ≤ δ)
    (a : α) (s : Finset α) (ha : a ∉ s) :
    ‖f (insert a s) - (f s + f {a} - f ∅)‖ ≤ δ := by
  have hunion : s ∪ {a} = insert a s := by ext x; simp
  have hinter : s ∩ {a} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := mem_inter.mp hx
    have hxa : x = a := mem_singleton.mp hx'.2
    exact ha (hxa ▸ hx'.1)
  have h := hmod s {a}
  rw [hunion, hinter] at h
  have heq : f (insert a s) - (f s + f {a} - f ∅) =
      -(f s + f {a} - f (insert a s) - f ∅) := by abel
  simpa only [heq, norm_neg] using h

/-- Uniform modular defects at most δ give an additive approximation with
error at most (|s|-1)δ. The empty set and every singleton are exact. -/
theorem singletonModel_error (f : Finset α → E) (δ : ℝ)
    (hmod : ∀ s t : Finset α,
      ‖f s + f t - f (s ∪ t) - f (s ∩ t)‖ ≤ δ)
    (s : Finset α) :
    ‖f s - singletonModel f s‖ ≤ ((s.card - 1 : ℕ) : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp [singletonModel]
  | @insert a s ha ih =>
    by_cases hs : s = ∅
    · subst s
      simp [singletonModel]
    · have hcard : 1 ≤ s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
      have hn : (insert a s).card - 1 = (s.card - 1) + 1 := by
        rw [card_insert_of_notMem ha]
        omega
      have hm : singletonModel f (insert a s) =
          singletonModel f s + f {a} - f ∅ := by
        simp only [singletonModel, sum_insert ha]
        abel
      have heq : f (insert a s) - singletonModel f (insert a s) =
          (f (insert a s) - (f s + f {a} - f ∅)) +
          (f s - singletonModel f s) := by
        rw [hm]
        abel
      rw [heq]
      calc
        _ ≤ ‖f (insert a s) - (f s + f {a} - f ∅)‖ +
            ‖f s - singletonModel f s‖ := norm_add_le _ _
        _ ≤ δ + ((s.card - 1 : ℕ) : ℝ) * δ :=
          add_le_add (insert_defect f δ hmod a s ha) ih
        _ = (((insert a s).card - 1 : ℕ) : ℝ) * δ := by
          rw [hn, Nat.cast_add, Nat.cast_one]
          ring

/-- A zero modular defect forces the singleton reconstruction exactly. -/
theorem exact_singletonModel (f : Finset α → E)
    (hmod : ∀ s t : Finset α,
      f s + f t = f (s ∪ t) + f (s ∩ t))
    (s : Finset α) : f s = singletonModel f s := by
  have hnorm : ∀ s t : Finset α,
      ‖f s + f t - f (s ∪ t) - f (s ∩ t)‖ ≤ (0 : ℝ) := by
    intro s t
    rw [hmod s t]
    simp
  have h := singletonModel_error f 0 hnorm s
  simpa only [mul_zero, norm_le_zero_iff, sub_eq_zero] using h

end NetworkInformation

end -- Palomar public export section
