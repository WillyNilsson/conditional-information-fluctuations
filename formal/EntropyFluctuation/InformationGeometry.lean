module

public import EntropyFluctuation.HilbertSchmidt
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

@[expose] public section

/-! Concrete covariance geometry of matrix observables. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem hsVector_inner (M N : Matrix n n ℂ) :
    inner ℂ (hsVector M) (hsVector N) = (star M * N).trace := by
  simp only [hsVector, PiLp.inner_apply, RCLike.inner_apply,
    Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Actual covariance pairing of observables acting on a square-root state. -/
theorem action_inner {ρ L : Matrix n n ℂ} (M : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hL : L.IsHermitian) :
    inner ℂ (hsVector (L * CFC.sqrt ρ)) (hsVector (M * CFC.sqrt ρ)) =
      (ρ * (L*M)).trace := by
  have hsqrt : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  rw [hsVector_inner, star_mul, hL.isSelfAdjoint.star_eq, hsqrt.isSelfAdjoint.star_eq]
  calc
    _ = (CFC.sqrt ρ * (L*M) * CFC.sqrt ρ).trace := by simp only [mul_assoc]
    _ = (CFC.sqrt ρ * CFC.sqrt ρ * (L*M)).trace := by rw [trace_mul_cycle]
    _ = _ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]

omit [DecidableEq n] in
/-- The trace pairing of two Hermitian matrices is real. -/
theorem trace_hermitian_pair_im {L M : Matrix n n ℂ}
    (hL : L.IsHermitian) (hM : M.IsHermitian) : (L*M).trace.im = 0 := by
  have hc : star ((L*M).trace) = (L*M).trace := by
    calc
      _ = (star (L*M)).trace := (Matrix.trace_conjTranspose (L*M)).symm
      _ = (M*L).trace := by rw [star_mul, hL.isSelfAdjoint.star_eq, hM.isSelfAdjoint.star_eq]
      _ = _ := Matrix.trace_mul_comm _ _
  have hi := congrArg Complex.im hc
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

/-- A covariance is real whenever one observable commutes with the state. -/
theorem action_inner_im_eq_zero_of_commute {ρ L M : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hL : L.IsHermitian) (hM : M.IsHermitian)
    (hc : Commute ρ M) :
    (inner ℂ (hsVector (L*CFC.sqrt ρ)) (hsVector (M*CFC.sqrt ρ))).im = 0 := by
  rw [action_inner M hρ hL]
  have hm : (M*ρ).IsHermitian :=
    (Matrix.IsHermitian.commute_iff hM hρ.isHermitian).mp hc.symm
  have ht : (ρ*(L*M)).trace = ((M*ρ)*L).trace := by
    rw [← mul_assoc, trace_mul_cycle]
  rw [ht]
  exact trace_hermitian_pair_im hm hL

/-- The centered self-information observable of an actual state. -/
def centeredSelfInformation (ρ : Matrix n n ℂ) (H : ℝ) : Matrix n n ℂ :=
  -CFC.log ρ - H • (1 : Matrix n n ℂ)

theorem centeredSelfInformation_hermitian (ρ : Matrix n n ℂ) (H : ℝ) :
    (centeredSelfInformation ρ H).IsHermitian := by
  exact (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian).neg.sub
    (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial H)))

theorem centeredSelfInformation_commute (ρ : Matrix n n ℂ) (H : ℝ) :
    Commute ρ (centeredSelfInformation ρ H) := by
  have hc : Commute ρ (CFC.log ρ) := ((Commute.refl ρ).cfc_real Real.log).symm
  exact hc.neg_right.sub_right ((Commute.one_right ρ).smul_right H)

/-- Nested information covariance is real after taking the outer marginal:
its larger observable is that marginal's own logarithm. -/
theorem self_information_covariance_real {ρ L : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hL : L.IsHermitian) (H : ℝ) :
    (inner ℂ (hsVector (L*CFC.sqrt ρ))
      (hsVector (centeredSelfInformation ρ H * CFC.sqrt ρ))).im = 0 :=
  action_inner_im_eq_zero_of_commute hρ hL (centeredSelfInformation_hermitian ρ H)
    (centeredSelfInformation_commute ρ H)

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
