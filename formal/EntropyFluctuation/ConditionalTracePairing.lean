module

public import EntropyFluctuation.ConditionalDefinitions

@[expose] public section

/-!
# Trace pairings for the tripartite marginal conventions

All statements here are finite-sum identities for the actual tensor embeddings.
The generic left-pairing proof follows the elementary calculation in QICLean's
`Algebra/PartialTrace.lean` (QICLean contributors, Apache-2.0).
-/

namespace EntropyFluctuation.ConditionalTraceMass

open Matrix Finset
open scoped Kronecker
noncomputable section

private theorem trace_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (M : Matrix α α ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp fun j => M j j

private theorem trace_mul_one_kronecker {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) (M : Matrix β β ℂ) :
    (X * ((1 : Matrix α α ℂ) ⊗ₖ M)).trace =
      (Matrix.of (fun b b' => ∑ a : α, X (a,b) (a,b')) * M).trace := by
  classical
  symm
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc
    (∑ x : β, ∑ y : β, ∑ i : α, X (i,x) (i,y) * M y x) =
        ∑ x : β, ∑ i : α, ∑ y : β, X (i,x) (i,y) * M y x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ i : α, ∑ x : β, ∑ y : β, X (i,x) (i,y) * M y x := by
      rw [Finset.sum_comm]

private theorem trace_mul_kronecker_one {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (X : Matrix (α × β) (α × β) ℂ) (M : Matrix α α ℂ) :
    (X * (M ⊗ₖ (1 : Matrix β β ℂ))).trace =
      (Matrix.of (fun a a' => ∑ b : β, X (a,b) (a',b)) * M).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

variable {dA dB dC : ℕ}

theorem trace_marginalAB (ρ : MatABC dA dB dC) :
    (marginalAB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, marginalAB, Fintype.sum_prod_type]

theorem trace_marginalBC (ρ : MatABC dA dB dC) :
    (marginalBC ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, marginalBC]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_marginalB (ρ : MatABC dA dB dC) :
    (marginalB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, marginalB, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem trace_mul_liftAB (ρ : MatABC dA dB dC)
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (ρ * liftAB M).trace = (marginalAB ρ * M).trace := by
  let e := Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)
  have hlift : (liftAB (dC := dC) M).submatrix e e =
      M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ) := by
    ext i j
    simp [liftAB, e]
  calc
    (ρ * liftAB M).trace = ((ρ * liftAB M).submatrix e e).trace :=
      (trace_reindex e (ρ * liftAB M)).symm
    _ = (ρ.submatrix e e * (M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ))).trace := by
      rw [← Matrix.submatrix_mul_equiv ρ (liftAB M) e e e, hlift]
    _ = (marginalAB ρ * M).trace := by
      have hmarg : Matrix.of (fun ab ab' => ∑ c : Fin dC,
          (ρ.submatrix e e) (ab,c) (ab',c)) = marginalAB ρ := by
        rfl
      have h := trace_mul_kronecker_one (ρ.submatrix e e) M
      rw [hmarg] at h
      exact h

theorem trace_mul_liftBC (ρ : MatABC dA dB dC)
    (M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) :
    (ρ * liftBC M).trace = (marginalBC ρ * M).trace := by
  exact trace_mul_one_kronecker ρ M

theorem liftAB_one_kronecker (M : Matrix (Fin dB) (Fin dB) ℂ) :
    liftAB (dC := dC) ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ M) = liftB M := by
  ext i j
  simp [liftAB, liftB, kroneckerMap_apply, mul_assoc]

theorem trace_mul_liftB (ρ : MatABC dA dB dC)
    (M : Matrix (Fin dB) (Fin dB) ℂ) :
    (ρ * liftB M).trace = (marginalB ρ * M).trace := by
  rw [← liftAB_one_kronecker, trace_mul_liftAB]
  exact trace_mul_one_kronecker (marginalAB ρ) M

theorem marginalAB_liftBC (ρ : MatABC dA dB dC) :
    marginalAB (liftBC (dA := dA) (marginalBC ρ)) =
      (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ marginalB ρ := by
  ext i j
  simp only [marginalAB, marginalBC, marginalB, liftBC, kroneckerMap_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
