module

public import EntropyFluctuation.InformationGeometry
public import QICLean.Analysis.FunctionalCalculus.CfcConjugation

@[expose] public section

/-! Basis-reindex invariance of actual information-vector geometry. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

@[simp] theorem algebraMap_reindex (e : m ≃ n) (r : ℝ) :
    (algebraMap ℝ (Matrix n n ℂ) r).submatrix e e =
      algebraMap ℝ (Matrix m m ℂ) r := by
  ext i j
  simp [Matrix.algebraMap_matrix_apply, e.injective.eq_iff]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem reindex_mono (e : m ≃ n) {X Y : Matrix n n ℂ} (h : X ≤ Y) :
    X.submatrix e e ≤ Y.submatrix e e := by
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).submatrix e
  exact sub_nonneg.mp hp.nonneg

omit [DecidableEq n] [DecidableEq m] in
theorem trace_reindex (e : m ≃ n) (M : Matrix n n ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

theorem log_reindex (e : m ≃ n) {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    CFC.log (M.submatrix e e) = (CFC.log M).submatrix e e := by
  exact Matrix.cfc_submatrix_equiv hM Real.log e.symm

theorem sqrt_reindex (e : m ≃ n) {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    CFC.sqrt (M.submatrix e e) = (CFC.sqrt M).submatrix e e := by
  rw [CFC.sqrt_eq_real_sqrt _ (hM.submatrix e).nonneg,
    CFC.sqrt_eq_real_sqrt _ hM.nonneg, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
  exact Matrix.cfc_submatrix_equiv hM.isHermitian Real.sqrt e.symm

theorem entropy_reindex (e : m ≃ n) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    -((ρ.submatrix e e) * CFC.log (ρ.submatrix e e)).trace.re =
      -(ρ * CFC.log ρ).trace.re := by
  rw [log_reindex e hρ, Matrix.submatrix_mul_equiv, trace_reindex]

omit [DecidableEq n] [DecidableEq m] in
theorem hsVector_reindex_inner (e : m ≃ n) (L M : Matrix n n ℂ) :
    inner ℂ (hsVector (L.submatrix e e)) (hsVector (M.submatrix e e)) =
      inner ℂ (hsVector L) (hsVector M) := by
  rw [hsVector_inner, hsVector_inner]
  change ((Lᴴ.submatrix e e) * M.submatrix e e).trace = _
  rw [Matrix.submatrix_mul_equiv, trace_reindex]
  rfl

omit [DecidableEq n] [DecidableEq m] in
theorem hsVector_reindex_norm (e : m ≃ n) (M : Matrix n n ℂ) :
    ‖hsVector (M.submatrix e e)‖ = ‖hsVector M‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsVector_norm_sq, hsVector_norm_sq]
  change (((Mᴴ).submatrix e e) * M.submatrix e e).trace.re = _
  rw [Matrix.submatrix_mul_equiv, trace_reindex]
  rfl

theorem action_reindex_norm (e : m ≃ n) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (K : Matrix n n ℂ) :
    ‖hsVector (K.submatrix e e * CFC.sqrt (ρ.submatrix e e))‖ =
      ‖hsVector (K * CFC.sqrt ρ)‖ := by
  rw [sqrt_reindex e hρ, Matrix.submatrix_mul_equiv, hsVector_reindex_norm]

theorem centeredSelfInformation_reindex (e : m ≃ n) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (H : ℝ) :
    centeredSelfInformation (ρ.submatrix e e) H =
      (centeredSelfInformation ρ H).submatrix e e := by
  ext i j
  simp [centeredSelfInformation, log_reindex e hρ,
    Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
