module

public import EntropyFluctuation.MatrixSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Concrete information vectors in finite-dimensional Hilbert--Schmidt space. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise vectorization with the actual Hilbert--Schmidt inner product. -/
def hsVector (M : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 (fun ij => M ij.1 ij.2)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem hsVector_add (M N : Matrix n n ℂ) :
    hsVector (M+N) = hsVector M + hsVector N := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] theorem hsVector_sub (M N : Matrix n n ℂ) :
    hsVector (M-N) = hsVector M - hsVector N := rfl
omit [Fintype n] [DecidableEq n] in
@[simp] theorem hsVector_zero : hsVector (0 : Matrix n n ℂ) = 0 := rfl

omit [DecidableEq n] in
theorem hsVector_norm_sq (M : Matrix n n ℂ) :
    ‖hsVector M‖^2 = (star M * M).trace.re := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [hsVector, PiLp.toLp_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Applying a Hermitian observable to the square-root state gives its second
moment as the actual squared Hilbert--Schmidt norm. -/
theorem action_norm_sq {ρ K : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hK : K.IsHermitian) :
    ‖hsVector (K * CFC.sqrt ρ)‖^2 = (ρ * K^2).trace.re := by
  have hsqrt : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  rw [hsVector_norm_sq, star_mul, hK.isSelfAdjoint.star_eq, hsqrt.isSelfAdjoint.star_eq]
  have he : (CFC.sqrt ρ * K * (K * CFC.sqrt ρ)).trace = (ρ * K^2).trace := by
    calc
      _ = (CFC.sqrt ρ * (K*K) * CFC.sqrt ρ).trace := by simp only [mul_assoc]
      _ = (CFC.sqrt ρ * CFC.sqrt ρ * (K*K)).trace := by
        rw [trace_mul_cycle]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, pow_two]
  rw [he]

omit [Fintype n] [DecidableEq n] in
theorem hsVector_eq_zero_iff (M : Matrix n n ℂ) : hsVector M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    simpa [hsVector] using congrArg (fun v : EuclideanSpace ℂ (n × n) => v (i,j)) h
  · intro h; rw [h, hsVector_zero]

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
