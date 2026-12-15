module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section

/-! Actual tripartite marginals and tensor embeddings. These entrywise
conventions are definitionally identical to the QICLean partial traces used
by the imported data-processing proof. Basic order statements are proved
here directly from principal submatrices. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {dA dB dC : ℕ}

abbrev ABC (dA dB dC : ℕ) := Fin dA × Fin dB × Fin dC
abbrev MatABC (dA dB dC : ℕ) := Matrix (ABC dA dB dC) (ABC dA dB dC) ℂ

def marginalAB (ρ : MatABC dA dB dC) : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun ab₁ ab₂ => ∑ c : Fin dC, ρ (ab₁.1, ab₁.2, c) (ab₂.1, ab₂.2, c)

def marginalBC (ρ : MatABC dA dB dC) : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ :=
  fun bc₁ bc₂ => ∑ a : Fin dA, ρ (a, bc₁) (a, bc₂)

def marginalB (ρ : MatABC dA dB dC) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun b₁ b₂ => ∑ a : Fin dA, ∑ c : Fin dC, ρ (a, b₁, c) (a, b₂, c)

def liftAB (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : MatABC dA dB dC :=
  (M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)).submatrix
    (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)).symm
    (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)).symm

def liftBC (M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) : MatABC dA dB dC :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ M

def liftB (M : Matrix (Fin dB) (Fin dB) ℂ) : MatABC dA dB dC :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ
    (M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ))

def conditionalLog (ρ : MatABC dA dB dC) : MatABC dA dB dC :=
  liftAB (CFC.log (marginalAB ρ)) + liftBC (CFC.log (marginalBC ρ)) -
    liftB (CFC.log (marginalB ρ))

def conditionalReference (ρ : MatABC dA dB dC) : MatABC dA dB dC :=
  NormedSpace.exp (conditionalLog ρ)

theorem marginalAB_eq_sum (ρ : MatABC dA dB dC) :
    marginalAB ρ = ∑ c : Fin dC,
      ρ.submatrix (fun ab => (ab.1, ab.2, c)) (fun ab => (ab.1, ab.2, c)) := by
  ext i j
  simp [marginalAB, Matrix.sum_apply]

theorem marginalBC_eq_sum (ρ : MatABC dA dB dC) :
    marginalBC ρ = ∑ a : Fin dA, ρ.submatrix (fun bc => (a, bc)) (fun bc => (a, bc)) := by
  ext i j
  simp [marginalBC, Matrix.sum_apply]

theorem marginalB_eq_sum (ρ : MatABC dA dB dC) :
    marginalB ρ = ∑ ac : Fin dA × Fin dC,
      ρ.submatrix (fun b => (ac.1, b, ac.2)) (fun b => (ac.1, b, ac.2)) := by
  ext i j
  simp [marginalB, Matrix.sum_apply, Fintype.sum_prod_type]

theorem marginalAB_posSemidef {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) :
    (marginalAB ρ).PosSemidef := by
  rw [marginalAB_eq_sum]
  exact Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _

theorem marginalBC_posSemidef {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) :
    (marginalBC ρ).PosSemidef := by
  rw [marginalBC_eq_sum]
  exact Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _

theorem marginalB_posSemidef {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) :
    (marginalB ρ).PosSemidef := by
  rw [marginalB_eq_sum]
  exact Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _

theorem marginalAB_posDef [NeZero dC] {ρ : MatABC dA dB dC} (hρ : ρ.PosDef) :
    (marginalAB ρ).PosDef := by
  rw [marginalAB_eq_sum]
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro c _
  apply hρ.submatrix
  intro i j hij
  exact Prod.ext (Prod.ext_iff.mp hij).1 (Prod.ext_iff.mp (Prod.ext_iff.mp hij).2).1

theorem marginalBC_posDef [NeZero dA] {ρ : MatABC dA dB dC} (hρ : ρ.PosDef) :
    (marginalBC ρ).PosDef := by
  rw [marginalBC_eq_sum]
  exact Matrix.posDef_sum Finset.univ_nonempty fun _ _ =>
    hρ.submatrix fun _ _ hij => (Prod.ext_iff.mp hij).2

theorem marginalB_posDef [NeZero dA] [NeZero dC] {ρ : MatABC dA dB dC} (hρ : ρ.PosDef) :
    (marginalB ρ).PosDef := by
  rw [marginalB_eq_sum]
  exact Matrix.posDef_sum Finset.univ_nonempty fun _ _ =>
    hρ.submatrix fun _ _ hij => (Prod.ext_iff.mp (Prod.ext_iff.mp hij).2).1

@[simp] theorem marginalAB_sub (X Y : MatABC dA dB dC) :
    marginalAB (X-Y) = marginalAB X - marginalAB Y := by
  ext i j; simp [marginalAB, sum_sub_distrib]
@[simp] theorem marginalBC_sub (X Y : MatABC dA dB dC) :
    marginalBC (X-Y) = marginalBC X - marginalBC Y := by
  ext i j; simp [marginalBC, sum_sub_distrib]
@[simp] theorem marginalB_sub (X Y : MatABC dA dB dC) :
    marginalB (X-Y) = marginalB X - marginalB Y := by
  ext i j; simp [marginalB, sum_sub_distrib]

theorem marginalAB_mono {X Y : MatABC dA dB dC} (h : X ≤ Y) :
    marginalAB X ≤ marginalAB Y := by
  have hp := marginalAB_posSemidef (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [marginalAB_sub, sub_nonneg] using hp.nonneg

theorem marginalBC_mono {X Y : MatABC dA dB dC} (h : X ≤ Y) :
    marginalBC X ≤ marginalBC Y := by
  have hp := marginalBC_posSemidef (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [marginalBC_sub, sub_nonneg] using hp.nonneg

theorem marginalB_mono {X Y : MatABC dA dB dC} (h : X ≤ Y) :
    marginalB X ≤ marginalB Y := by
  have hp := marginalB_posSemidef (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [marginalB_sub, sub_nonneg] using hp.nonneg

@[simp] theorem marginalAB_algebraMap (r : ℝ) :
    marginalAB (algebraMap ℝ (MatABC dA dB dC) r) =
      algebraMap ℝ (Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) ((dC : ℝ)*r) := by
  ext i j
  simp [marginalAB, Matrix.algebraMap_matrix_apply, Prod.ext_iff]

@[simp] theorem marginalBC_algebraMap (r : ℝ) :
    marginalBC (algebraMap ℝ (MatABC dA dB dC) r) =
      algebraMap ℝ (Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) ((dA : ℝ)*r) := by
  ext i j
  simp [marginalBC, Matrix.algebraMap_matrix_apply, Prod.ext_iff]

@[simp] theorem marginalB_algebraMap (r : ℝ) :
    marginalB (algebraMap ℝ (MatABC dA dB dC) r) =
      algebraMap ℝ (Matrix (Fin dB) (Fin dB) ℂ) ((dA : ℝ)*(dC : ℝ)*r) := by
  ext i j
  simp [marginalB, Matrix.algebraMap_matrix_apply, Prod.ext_iff]
  split_ifs <;> simp_all [mul_assoc]

theorem liftAB_posSemidef {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hM : M.PosSemidef) : (liftAB (dC := dC) M).PosSemidef := by
  exact (hM.kronecker (Matrix.PosDef.one (n := Fin dC)).posSemidef).submatrix _

theorem liftBC_posSemidef {M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ}
    (hM : M.PosSemidef) : (liftBC (dA := dA) M).PosSemidef := by
  exact (Matrix.PosDef.one (n := Fin dA)).posSemidef.kronecker hM

theorem liftB_posSemidef {M : Matrix (Fin dB) (Fin dB) ℂ}
    (hM : M.PosSemidef) : (liftB (dA := dA) (dC := dC) M).PosSemidef := by
  exact (Matrix.PosDef.one (n := Fin dA)).posSemidef.kronecker
    (hM.kronecker (Matrix.PosDef.one (n := Fin dC)).posSemidef)

@[simp] theorem liftAB_sub (M N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    liftAB (dC := dC) (M-N) = liftAB M - liftAB N := by
  ext i j; simp [liftAB, kroneckerMap_apply, sub_mul]
@[simp] theorem liftBC_sub (M N : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) :
    liftBC (dA := dA) (M-N) = liftBC M - liftBC N := by
  ext i j; simp [liftBC, kroneckerMap_apply, mul_sub]
@[simp] theorem liftB_sub (M N : Matrix (Fin dB) (Fin dB) ℂ) :
    liftB (dA := dA) (dC := dC) (M-N) = liftB M - liftB N := by
  ext i j; simp [liftB, kroneckerMap_apply, mul_sub, sub_mul]

theorem liftAB_mono {M N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (h : M ≤ N) : liftAB (dC := dC) M ≤ liftAB N := by
  have hp := liftAB_posSemidef (dC := dC)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [liftAB_sub, sub_nonneg] using hp.nonneg
theorem liftBC_mono {M N : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ}
    (h : M ≤ N) : liftBC (dA := dA) M ≤ liftBC N := by
  have hp := liftBC_posSemidef (dA := dA)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [liftBC_sub, sub_nonneg] using hp.nonneg
theorem liftB_mono {M N : Matrix (Fin dB) (Fin dB) ℂ}
    (h : M ≤ N) : liftB (dA := dA) (dC := dC) M ≤ liftB N := by
  have hp := liftB_posSemidef (dA := dA) (dC := dC)
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [liftB_sub, sub_nonneg] using hp.nonneg

@[simp] theorem liftAB_algebraMap (r : ℝ) :
    liftAB (dC := dC)
      (algebraMap ℝ (Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) r) =
      algebraMap ℝ (MatABC dA dB dC) r := by
  ext i j
  simp [liftAB, kroneckerMap_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply,
    Prod.ext_iff]
  split_ifs <;> simp_all

@[simp] theorem liftBC_algebraMap (r : ℝ) :
    liftBC (dA := dA)
      (algebraMap ℝ (Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) r) =
      algebraMap ℝ (MatABC dA dB dC) r := by
  ext i j
  simp [liftBC, kroneckerMap_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply,
    Prod.ext_iff]
  split_ifs <;> simp_all

@[simp] theorem liftB_algebraMap (r : ℝ) :
    liftB (dA := dA) (dC := dC)
      (algebraMap ℝ (Matrix (Fin dB) (Fin dB) ℂ) r) =
      algebraMap ℝ (MatABC dA dB dC) r := by
  ext i j
  simp [liftB, kroneckerMap_apply, Matrix.algebraMap_matrix_apply, Matrix.one_apply,
    Prod.ext_iff]
  split_ifs <;> simp_all

theorem liftAB_hermitian {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (hM : M.IsHermitian) : (liftAB (dC := dC) M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [liftAB, Matrix.submatrix_apply, kroneckerMap_apply,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  by_cases h : i.2.2 = j.2.2
  · simpa [h, eq_comm] using hM.apply (i.1, i.2.1) (j.1, j.2.1)
  · simp [h, Ne.symm h]

theorem liftBC_hermitian {M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ}
    (hM : M.IsHermitian) : (liftBC (dA := dA) M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [liftBC, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i.1 = j.1
  · simpa [h, eq_comm] using hM.apply i.2 j.2
  · simp [h, Ne.symm h]

theorem liftB_hermitian {M : Matrix (Fin dB) (Fin dB) ℂ}
    (hM : M.IsHermitian) : (liftB (dA := dA) (dC := dC) M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [liftB, kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : i.1 = j.1
  · by_cases hc : i.2.2 = j.2.2
    · simpa [ha, hc, eq_comm] using hM.apply i.2.1 j.2.1
    · simp [hc, Ne.symm hc]
  · simp [ha, Ne.symm ha]

theorem conditionalLog_hermitian (ρ : MatABC dA dB dC) :
    (conditionalLog ρ).IsHermitian :=
  ((liftAB_hermitian IsSelfAdjoint.log.isHermitian).add
    (liftBC_hermitian IsSelfAdjoint.log.isHermitian)).sub
    (liftB_hermitian IsSelfAdjoint.log.isHermitian)

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
