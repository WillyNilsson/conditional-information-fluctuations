module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

@[expose] public section

namespace EntropyFluctuation.Sharpness
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

def realDiagonalHom : (n → ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun d := diagonal (fun i => (d i : ℂ))
  map_zero' := by ext i j; simp
  map_one' := by ext i j; simp [diagonal, Matrix.one_apply]
  map_add' := by intros; simp [← diagonal_add]
  map_mul' := by intros; simp [diagonal_mul_diagonal]
  commutes' := by intro r; ext i j; simp [diagonal, Matrix.algebraMap_matrix_apply]
  map_star' := by
    intro d
    ext i j
    by_cases h : i = j
    · subst j; simp [diagonal]
    · simp [diagonal, h, Ne.symm h]

theorem spectrum_real_diagonal (d : n → ℝ) :
    spectrum ℝ (diagonal (fun i => (d i : ℂ))) = Set.range d := by
  ext x
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  simp

def diagonalCFCHom (d : n → ℝ) :
    C(spectrum ℝ (diagonal (fun i => (d i : ℂ))), ℝ) →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun g := diagonal (fun i => (g ⟨d i, by rw [spectrum_real_diagonal]; exact ⟨i,rfl⟩⟩ : ℂ))
  map_zero' := by ext i j; simp
  map_one' := by
    change diagonal (fun _ : n => (1 : ℂ)) = 1
    ext i j
    simp [diagonal, Matrix.one_apply]
  map_add' := by intros; simp [← diagonal_add]
  map_mul' := by intros; simp [diagonal_mul_diagonal]
  commutes' := by
    intro r
    change diagonal (fun _ : n => (r : ℂ)) = algebraMap ℝ (Matrix n n ℂ) r
    exact (Matrix.algebraMap_eq_diagonal r).symm
  map_star' := by
    intro g
    ext i j
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq, star_apply, Complex.star_def, Complex.conj_ofReal]
      rfl
    · simp [diagonal, h, Ne.symm h]

theorem cfc_real_diagonal (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => (f (d i) : ℂ)) := by
  let A : Matrix n n ℂ := diagonal (fun i => (d i : ℂ))
  have hA : IsSelfAdjoint A := by
    change (diagonal (fun i => (d i : ℂ))).IsHermitian
    apply isHermitian_diagonal_of_self_adjoint
    ext i
    simp
  have hf : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have : FiniteDimensional ℝ C(spectrum ℝ A, ℝ) :=
    FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ)) DFunLike.coe_injective
  have hcont : Continuous (diagonalCFCHom d) :=
    (diagonalCFCHom d).toLinearMap.continuous_of_finiteDimensional
  have hid : diagonalCFCHom d (.restrict (spectrum ℝ A) (.id ℝ)) = A := by
    ext i j
    simp [diagonalCFCHom, A]
  have heq := cfcHom_eq_of_continuous_of_map_id hA (diagonalCFCHom d) hcont hid
  change cfc f A = _
  rw [cfc_apply f A hA hf, heq]
  rfl

theorem log_real_diagonal (d : n → ℝ) :
    CFC.log (diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => (Real.log (d i) : ℂ)) :=
  cfc_real_diagonal Real.log d

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
