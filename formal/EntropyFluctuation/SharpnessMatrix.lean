module

public import EntropyFluctuation.Sharpness
public import EntropyFluctuation.SharpnessDiagonal
public import EntropyFluctuation.ConditionalDefinitions
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! Concrete faithful diagonal tripartite states realizing the classical
sharpness family.  The middle system has dimension one. -/
namespace EntropyFluctuation.Sharpness
open Matrix Finset ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section

def finProbability (r : ℝ) (k : ℕ) (i j : Fin (k+1)) : ℝ :=
  probability r (finSuccEquiv k i) (finSuccEquiv k j)

def finMarginal (r : ℝ) (k : ℕ) (i : Fin (k+1)) : ℝ :=
  marginal r (finSuccEquiv k i)

def state (r : ℝ) (k : ℕ) : MatABC (k+1) 1 (k+1) :=
  diagonal (fun z => (finProbability r k z.1 z.2.2 : ℂ))

theorem fin_sum_transfer {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Option (Fin k) → M) :
    (∑ i : Fin (k+1), f (finSuccEquiv k i)) = ∑ i, f i :=
  (finSuccEquiv k).sum_comp f

theorem fin_double_sum_transfer {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : Option (Fin k) → Option (Fin k) → M) :
    (∑ i : Fin (k+1), ∑ j : Fin (k+1), f (finSuccEquiv k i) (finSuccEquiv k j)) =
      ∑ i, ∑ j, f i j := by
  simp_rw [fin_sum_transfer]
  exact fin_sum_transfer k (fun i => ∑ j, f i j)

theorem finProbability_sum (r : ℝ) (k : ℕ) (hr : 0 < r) :
    (∑ i : Fin (k+1), ∑ j : Fin (k+1), finProbability r k i j) = 1 := by
  unfold finProbability
  rw [fin_double_sum_transfer, probability_sum r k hr]

theorem finMarginal_row (r : ℝ) (k : ℕ) (i : Fin (k+1)) :
    (∑ j, finProbability r k i j) = finMarginal r k i := by
  unfold finProbability finMarginal marginal
  exact fin_sum_transfer k _

theorem finMarginal_column (r : ℝ) (k : ℕ) (j : Fin (k+1)) :
    (∑ i, finProbability r k i j) = finMarginal r k j := by
  unfold finProbability finMarginal
  rw [fin_sum_transfer k (fun i => probability r i (finSuccEquiv k j))]
  exact (marginal_is_column r _).symm

theorem state_posDef (r : ℝ) (k : ℕ) (hr : 0 < r) : (state r k).PosDef := by
  apply Matrix.PosDef.diagonal
  intro z
  exact_mod_cast probability_pos r hr (finSuccEquiv k z.1) (finSuccEquiv k z.2.2)

theorem state_trace (r : ℝ) (k : ℕ) (hr : 0 < r) : (state r k).trace = 1 := by
  simp only [state, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_one]
  norm_cast
  exact finProbability_sum r k hr

theorem state_marginalAB (r : ℝ) (k : ℕ) :
    marginalAB (state r k) = diagonal (fun z => (finMarginal r k z.1 : ℂ)) := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  have hb : b' = b := Subsingleton.elim _ _
  subst b'
  by_cases ha : a = a'
  · subst a'
    simp only [marginalAB, state, diagonal_apply_eq]
    rw [← Complex.ofReal_sum, finMarginal_row]
  · simp [marginalAB, state, diagonal, Prod.ext_iff, ha]

theorem state_marginalBC (r : ℝ) (k : ℕ) :
    marginalBC (state r k) = diagonal (fun z => (finMarginal r k z.2 : ℂ)) := by
  ext ⟨b,c⟩ ⟨b',c'⟩
  have hb : b' = b := Subsingleton.elim _ _
  subst b'
  by_cases hc : c = c'
  · subst c'
    simp only [marginalBC, state, diagonal_apply_eq]
    rw [← Complex.ofReal_sum, finMarginal_column]
  · simp [marginalBC, state, diagonal, Prod.ext_iff, hc]

theorem state_marginalB (r : ℝ) (k : ℕ) (hr : 0 < r) :
    marginalB (state r k) = 1 := by
  ext b b'
  have hb : b' = b := Subsingleton.elim _ _
  subst b'
  simp only [marginalB, state, diagonal_apply_eq, Matrix.one_apply_eq]
  norm_cast
  exact finProbability_sum r k hr

theorem liftAB_diagonal {dA dB dC : ℕ} (d : Fin dA × Fin dB → ℂ) :
    liftAB (dC := dC) (diagonal d) = diagonal (fun z => d (z.1,z.2.1)) := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp only [liftAB, submatrix_apply, Equiv.prodAssoc_symm_apply, kronecker_apply,
    diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem liftBC_diagonal {dA dB dC : ℕ} (d : Fin dB × Fin dC → ℂ) :
    liftBC (dA := dA) (diagonal d) = diagonal (fun z => d z.2) := by
  ext ⟨a,b,c⟩ ⟨a',b',c'⟩
  simp only [liftBC, kronecker_apply, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem state_conditionalLog (r : ℝ) (k : ℕ) (hr : 0 < r) :
    conditionalLog (state r k) = diagonal (fun z =>
      ((Real.log (finMarginal r k z.1) + Real.log (finMarginal r k z.2.2) : ℝ) : ℂ)) := by
  rw [conditionalLog, state_marginalAB, state_marginalBC, state_marginalB r k hr,
    log_real_diagonal, log_real_diagonal, CFC.log_one]
  simp only [liftB, kronecker_zero, zero_kronecker, sub_zero]
  rw [liftAB_diagonal, liftBC_diagonal, diagonal_add]
  apply congrArg diagonal
  funext z
  exact (Complex.ofReal_add _ _).symm

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
