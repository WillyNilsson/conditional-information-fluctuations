module

public import EntropyFluctuation.SharpScalar

@[expose] public section

/-! Positive exponential moments with a subnormalized exponential law.
The pointwise comparison is adapted from InformationUnification/SharpScalar.lean
in the same repository; all finite-law results here retain or bound the actual
Laplace mass rather than assume it equals one. -/
namespace EntropyFluctuation.Scalar
open Finset
noncomputable section

def exponentialRatio (t M : ℝ) : ℝ := t ^ 2 * kernel (-t * M) / kernel M

def exponentialCoefficient (t M : ℝ) : ℝ := t + exponentialRatio t M

theorem exponential_ratio_nonnegative (t M : ℝ) : 0 ≤ exponentialRatio t M := by
  exact div_nonneg (mul_nonneg (sq_nonneg t) (kernel_positive _).le)
    (kernel_positive M).le

/-- Positive exponential remainders are controlled by the normalized
negative exponential remainder, at every nonnegative order. -/
theorem positive_exponential_remainder (t M x : ℝ) (ht : 0 ≤ t) (hx : x ≤ M) :
    remainder (-t * x) ≤ exponentialRatio t M * remainder x := by
  have hg : kernel (-t * x) ≤ kernel (-t * M) :=
    kernel_antitone (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)])
  have hu : remainder (-t * x) ≤ (t ^ 2 * kernel (-t * M)) * x ^ 2 := by
    rw [remainder_eq_square_mul_kernel]
    have hs := mul_le_mul_of_nonneg_left hg (sq_nonneg (-t * x))
    nlinarith only [hs]
  have hk := (kernel_positive M).ne'
  calc
    _ ≤ (t ^ 2 * kernel (-t * M)) * x ^ 2 := hu
    _ = exponentialRatio t M * (kernel M * x ^ 2) := by
      unfold exponentialRatio
      field_simp
    _ ≤ exponentialRatio t M * remainder x :=
      mul_le_mul_of_nonneg_left (sharp_scalar_minorant M x hx)
        (exponential_ratio_nonnegative t M)

theorem positive_exponential_pointwise (t M x : ℝ) (ht : 0 ≤ t) (hx : x ≤ M) :
    Real.exp (t * x) ≤ 1 + t * x + exponentialRatio t M * remainder x := by
  have h := positive_exponential_remainder t M x ht hx
  unfold remainder at h
  simp only [neg_mul, neg_neg] at h
  unfold remainder
  linarith

theorem exponential_ratio_formula (t M : ℝ) (hm : M ≠ 0) :
    exponentialRatio t M = remainder (-t * M) / remainder M := by
  rw [remainder_eq_square_mul_kernel, remainder_eq_square_mul_kernel]
  unfold exponentialRatio
  have hk := (kernel_positive M).ne'
  field_simp

theorem exponential_coefficient_formula (t M : ℝ) (hm : M ≠ 0) :
    exponentialCoefficient t M =
      t + (Real.exp (t * M) - 1 - t * M) / (Real.exp (-M) - 1 + M) := by
  unfold exponentialCoefficient
  rw [exponential_ratio_formula t M hm]
  simp only [remainder, neg_mul, neg_neg, sub_eq_add_neg]

theorem exponential_coefficient_zero (t : ℝ) : exponentialCoefficient t 0 = t + t ^ 2 := by
  norm_num [exponentialCoefficient, exponentialRatio, kernel_zero]


/-- The finite-law bound retains the exact mass of the reference. -/
theorem positive_moment_with_laplace_mass {I : Type*} [Fintype I]
    (w U : I → ℝ) (t M : ℝ) (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * Real.exp (t * U i) ≤
      1 + exponentialCoefficient t M * ∑ i, w i * U i +
        exponentialRatio t M * ((∑ i, w i * Real.exp (-U i)) - 1) := by
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ =>
    mul_le_mul_of_nonneg_left (positive_exponential_pointwise t M (U i) ht (hupper i))
      (hw i))
  have hr : (∑ i, w i * remainder (U i)) =
      (∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1 := by
    simp only [remainder, mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
      hunit]
    ring
  have he : (∑ i, w i * (1 + t * U i + exponentialRatio t M * remainder (U i))) =
      1 + exponentialCoefficient t M * ∑ i, w i * U i +
        exponentialRatio t M * ((∑ i, w i * Real.exp (-U i)) - 1) := by
    have hi (i : I) : w i * (1 + t * U i + exponentialRatio t M * remainder (U i)) =
        w i + t * (w i * U i) + exponentialRatio t M * (w i * remainder (U i)) := by ring
    simp only [hi, sum_add_distrib, ← mul_sum, hunit, hr]
    unfold exponentialCoefficient
    ring
  rwa [he] at hs

/-- Positive-order exponential moments with reference mass at most one. -/
theorem sharp_positive_exponential_moment_bound {I : Type*} [Fintype I]
    (w U : I → ℝ) (t M : ℝ) (ht : 0 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M) :
    ∑ i, w i * Real.exp (t * U i) ≤
      1 + exponentialCoefficient t M * ∑ i, w i * U i := by
  have hs := positive_moment_with_laplace_mass w U t M ht hw hunit hupper
  have hz : exponentialRatio t M * ((∑ i, w i * Real.exp (-U i)) - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (exponential_ratio_nonnegative t M)
      (sub_nonpos.mpr hlaplace)
  linarith

end
end EntropyFluctuation.Scalar

end -- Palomar public export section
