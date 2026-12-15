module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! Sharp finite likelihood-law comparison, including the zero endpoint.

The integral-kernel proof and pointwise coefficient are adapted, with
namespace changes, from InformationUnification/SharpScalar.lean at
OpenAIAnthropicMathExtensions commit
9c85e817994522f61e912f7466e802c373ce39f5.
The finite-law results below extend its normalization equality to an
exponential moment at most one, retaining the actual exponential mass.
The scalar argument is an integral remainder identity with no singularity at
zero. The finite-law theorems make all normalization, support and moment
conditions explicit and may be applied to a classical reduction of a quantum
problem after those conditions have been established. -/
namespace EntropyFluctuation.Scalar
open Finset MeasureTheory
noncomputable section

def remainder (x : ℝ) : ℝ := Real.exp (-x) - 1 + x

def kernel (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-x * s)

private theorem integrand_continuous (x : ℝ) :
    Continuous (fun s : ℝ => (1 - s) * Real.exp (-x * s)) := by fun_prop

private theorem primitive_derivative (x s : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + x * (t - 1)) * Real.exp (-x * t))
      (x ^ 2 * ((1 - s) * Real.exp (-x * s))) s := by
  convert ((((hasDerivAt_id s).sub_const 1).const_mul x).const_add 1).mul
    (((hasDerivAt_id s).const_mul (-x)).exp) using 1
  all_goals first | rfl | (dsimp; ring)

/-- Exact integral remainder, valid at zero as well as either sign of x. -/
theorem remainder_eq_square_mul_kernel (x : ℝ) : remainder x = x ^ 2 * kernel x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_derivative x s)
    ((continuous_const.mul (integrand_continuous x)).intervalIntegrable (0 : ℝ) 1)
  rw [intervalIntegral.integral_const_mul] at h
  have h' : x ^ 2 * kernel x = Real.exp (-x) - (1 - x) := by
    simpa [kernel, sub_eq_add_neg] using h
  unfold remainder
  linarith

theorem kernel_antitone : Antitone kernel := by
  intro x y hxy
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((integrand_continuous y).intervalIntegrable 0 1)
    ((integrand_continuous x).intervalIntegrable 0 1)
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hs.1]

/-- Multiplication form of the optimal pointwise quadratic minorant. -/
theorem sharp_scalar_minorant (M x : ℝ) (hx : x ≤ M) :
    kernel M * x ^ 2 ≤ remainder x := by
  rw [remainder_eq_square_mul_kernel]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (kernel_antitone hx))]

theorem kernel_zero : kernel 0 = 1 / 2 := by
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => t - t * t / 2) (1 - s) s := by
    convert (hasDerivAt_id s).sub
      (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2) using 1
    all_goals first | rfl | (dsimp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s : ℝ => 1 - s) by fun_prop).intervalIntegrable (0 : ℝ) 1)
  norm_num at h
  simpa [kernel] using h

theorem kernel_positive (M : ℝ) : 0 < kernel M := by
  by_cases hm : M = 0
  · rw [hm, kernel_zero]
    norm_num
  have he := Real.add_one_lt_exp (neg_ne_zero.mpr hm)
  have hr : 0 < remainder M := by unfold remainder; linarith
  rw [remainder_eq_square_mul_kernel] at hr
  exact pos_of_mul_pos_right hr (sq_nonneg M)

/-- The sharp coefficient. The integral definition handles M=0. -/
def coefficient (M : ℝ) : ℝ := 1 / kernel M

theorem coefficient_positive (M : ℝ) : 0 < coefficient M :=
  one_div_pos.mpr (kernel_positive M)

theorem coefficient_zero : coefficient 0 = 2 := by
  norm_num [coefficient, kernel_zero]

theorem coefficient_formula (M : ℝ) (hm : M ≠ 0) :
    coefficient M = M ^ 2 / (Real.exp (-M) - 1 + M) := by
  rw [← remainder, remainder_eq_square_mul_kernel]
  unfold coefficient
  field_simp

/-- Optimal pointwise bound, with exact coefficient and no sign requirement
on x or M beyond x≤M. -/
theorem sharp_scalar_bound (M x : ℝ) (hx : x ≤ M) :
    x ^ 2 ≤ coefficient M * remainder x := by
  have h := sharp_scalar_minorant M x hx
  unfold coefficient
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ (kernel_positive M)).mpr
  simpa [mul_comm] using h

theorem scalar_coefficient_is_best (M c : ℝ) (hm : M ≠ 0)
    (h : ∀ x : ℝ, x ≤ M → x ^ 2 ≤ c * remainder x) : coefficient M ≤ c := by
  have hp := kernel_positive M
  have hM := h M le_rfl
  rw [remainder_eq_square_mul_kernel] at hM
  have hs : 0 < M ^ 2 := sq_pos_of_ne_zero hm
  unfold coefficient
  apply (div_le_iff₀ hp).mpr
  nlinarith

/-- Finite-law transfer retaining the exact exponential mass. No Laplace
normalization or upper bound on that mass is assumed here. -/
theorem second_moment_with_laplace_mass {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * U i ^ 2 ≤ coefficient M *
      ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) := by
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (sharp_scalar_bound M (U i) (hupper i)) (hw i))
  have he : (∑ i, w i * (coefficient M * remainder (U i))) =
      coefficient M * ((∑ i, w i * U i) +
        (∑ i, w i * Real.exp (-U i)) - ∑ i, w i) := by
    calc
      _ = coefficient M * ∑ i,
          (w i * U i + w i * Real.exp (-U i) - w i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold remainder
        ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib]
  rw [he, hunit] at hs
  exact hs

/-- The subnormalized exponential law gives the sharp second-moment bound. -/
theorem sharp_second_moment_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * U i ^ 2 ≤ coefficient M * ∑ i, w i * U i := by
  calc
    _ ≤ coefficient M *
        ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) :=
      second_moment_with_laplace_mass w U M hw hunit hupper
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (coefficient_positive M).le

/-- The centered second moment is the raw second moment minus the squared mean. -/
theorem variance_identity {I : Type*} [Fintype I]
    (w U : I → ℝ) (hunit : ∑ i, w i = 1) :
    (∑ i, w i * (U i - ∑ j, w j * U j) ^ 2) =
      (∑ i, w i * U i ^ 2) - (∑ i, w i * U i) ^ 2 := by
  simp only [sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have he : (∑ i, w i * (2 * U i * ∑ j, w j * U j)) =
      2 * (∑ i, w i * U i) ^ 2 := by
    calc
      _ = ∑ i, (w i * U i) * (2 * ∑ j, w j * U j) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← sum_mul]; ring
  rw [he, ← sum_mul, hunit]
  ring

/-- Variance estimate retaining the actual exponential mass. -/
theorem variance_with_laplace_mass {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * (U i - ∑ j, w j * U j) ^ 2 ≤
      coefficient M *
        ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) -
      (∑ i, w i * U i) ^ 2 := by
  rw [variance_identity w U hunit]
  exact sub_le_sub_right (second_moment_with_laplace_mass w U M hw hunit hupper) _

/-- Sharp variance bound for an exponential moment at most one. -/
theorem sharp_variance_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * (U i - ∑ j, w j * U j) ^ 2 ≤
      coefficient M * (∑ i, w i * U i) - (∑ i, w i * U i) ^ 2 := by
  rw [variance_identity w U hunit]
  exact sub_le_sub_right (sharp_second_moment_bound w U M hw hunit hlaplace hupper) _

/-- Subnormalization forces a nonnegative information mean. -/
theorem mean_nonnegative {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M) :
    0 ≤ ∑ i, w i * U i := by
  have hz : 0 ≤ ∑ i, w i * U i ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h := sharp_second_moment_bound w U M hw hunit hlaplace hupper
  exact nonneg_of_mul_nonneg_right (hz.trans h) (coefficient_positive M)

/-- An upper endpoint of zero forces both moments to vanish, even when the
exponential normalization is only an inequality. -/
theorem zero_endpoint {I : Type*} [Fintype I] (w U : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ 0) :
    (∑ i, w i * U i = 0) ∧ (∑ i, w i * U i ^ 2 = 0) := by
  have hd : (∑ i, w i * U i) ≤ 0 :=
    sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hupper i))
  have hs : 0 ≤ ∑ i, w i * U i ^ 2 :=
    sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hb := sharp_second_moment_bound w U 0 hw hunit hlaplace hupper
  rw [coefficient_zero] at hb
  constructor <;> linarith

end
end EntropyFluctuation.Scalar

end -- Palomar public export section
