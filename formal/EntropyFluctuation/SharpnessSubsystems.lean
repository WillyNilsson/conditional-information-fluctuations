module

public import EntropyFluctuation.ConditionalDefinitions
public import EntropyFluctuation.HilbertSchmidt

@[expose] public section

/-! Actual finite-dimensional subsystem reductions, specified by a basis
factorization. These definitions cover arbitrary finite tensor subsystems. -/
namespace EntropyFluctuation.EntropyGradient
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {n a b : Type*} [Fintype n] [Fintype a] [Fintype b]
  [DecidableEq n] [DecidableEq a] [DecidableEq b]

def reduce (e : n ≃ a × b) (ρ : Matrix n n ℂ) : Matrix a a ℂ :=
  fun i j => ∑ k : b, ρ (e.symm (i,k)) (e.symm (j,k))

def reduceMap (e : n ≃ a × b) : Matrix n n ℂ →ₗ[ℝ] Matrix a a ℂ where
  toFun := reduce e
  map_add' := by intro X Y; ext i j; simp [reduce, Finset.sum_add_distrib]
  map_smul' := by intro t X; ext i j; simp [reduce, Finset.smul_sum]

def embed (e : n ≃ a × b) (M : Matrix a a ℂ) : Matrix n n ℂ :=
  (M ⊗ₖ (1 : Matrix b b ℂ)).submatrix e e

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_eq_sum (e : n ≃ a × b) (ρ : Matrix n n ℂ) :
    reduce e ρ = ∑ k : b, ρ.submatrix (fun i => e.symm (i,k)) (fun i => e.symm (i,k)) := by
  ext i j
  simp [reduce, Matrix.sum_apply]

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_posDef [Nonempty b] (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) : (reduce e ρ).PosDef := by
  rw [reduce_eq_sum]
  apply Matrix.posDef_sum univ_nonempty
  intro k _
  apply hρ.submatrix
  intro i j hij
  exact (Prod.mk.inj (e.symm.injective hij)).1

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_hermitian (e : n ≃ a × b) {X : Matrix n n ℂ}
    (hX : X.IsHermitian) : (reduce e X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [reduce, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact hX.apply _ _

omit [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_trace (e : n ≃ a × b) (X : Matrix n n ℂ) :
    (reduce e X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, reduce]
  simpa only [Fintype.sum_prod_type] using e.symm.sum_comp (fun i => X i i)

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_linear (e : n ≃ a × b) (ρ X : Matrix n n ℂ) (t : ℝ) :
    reduce e (ρ+t•X) = reduce e ρ + t • reduce e X := by
  exact map_add (reduceMap e) ρ (t•X) |>.trans (by rw [map_smul]; rfl)

omit [Fintype n] [Fintype a] [Fintype b] [DecidableEq n] [DecidableEq a] in
theorem embed_hermitian (e : n ≃ a × b) {M : Matrix a a ℂ}
    (hM : M.IsHermitian) : (embed e M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [embed, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : (e i).2 = (e j).2
  · simpa [h,eq_comm] using hM.apply (e i).1 (e j).1
  · simp [h,Ne.symm h]

omit [DecidableEq n] [DecidableEq a] [DecidableEq b] in
private theorem trace_reindex (e : n ≃ a × b) (X : Matrix n n ℂ) :
    (X.submatrix e.symm e.symm).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => X i i)

omit [DecidableEq a] in
private theorem trace_tensor_pair (X : Matrix (a × b) (a × b) ℂ) (M : Matrix a a ℂ) :
    (X * (M ⊗ₖ (1 : Matrix b b ℂ))).trace =
      (Matrix.of (fun i j => ∑ k : b, X (i,k) (j,k)) * M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

omit [DecidableEq n] [DecidableEq a] in
theorem trace_embed_reduce (e : n ≃ a × b) (X : Matrix n n ℂ) (M : Matrix a a ℂ) :
    (X * embed e M).trace = (reduce e X * M).trace := by
  have hlift : (embed e M).submatrix e.symm e.symm = M ⊗ₖ (1 : Matrix b b ℂ) := by
    ext i j
    simp [embed]
  calc
    _ = ((X * embed e M).submatrix e.symm e.symm).trace := (trace_reindex e _).symm
    _ = (X.submatrix e.symm e.symm * (M ⊗ₖ (1 : Matrix b b ℂ))).trace := by
      rw [← Matrix.submatrix_mul_equiv X (embed e M) e.symm e.symm e.symm, hlift]
    _ = _ := trace_tensor_pair _ _

end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
