module

public import EntropyFluctuation.CovarianceTail
public import Mathlib.Analysis.Complex.Norm

@[expose] public section

/-! Control of imaginary covariance from actual modular defects and the
nested-pair reality property of information vectors. -/
namespace EntropyFluctuation.ImaginaryCovariance
open Finset
open scoped Classical
noncomputable section

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Lattice L]

/-- Nested-pair reality removes three of the four terms in the imaginary
part of the modular-defect inner product. -/
theorem imaginary_from_defect (f : L → E)
    (hnested : ∀ x y, (x ≤ y ∨ y ≤ x) → (inner ℂ (f x) (f y)).im = 0)
    (x y : L) :
    (inner ℂ (f x) (f x + f y - f (x ⊓ y) - f (x ⊔ y))).im =
      (inner ℂ (f x) (f y)).im := by
  have hself : (inner ℂ (f x) (f x)).im = 0 := inner_self_im (𝕜 := ℂ) _
  simp only [inner_sub_right, inner_add_right, Complex.sub_im, Complex.add_im,
    hself, hnested x (x ⊓ y) (Or.inr inf_le_left),
    hnested x (x ⊔ y) (Or.inl le_sup_left), zero_add, sub_zero]

/-- The expected noncommutativity is small whenever the vector-valued
modular defect is small; this does not assert operator commutativity. -/
theorem imaginary_covariance_bound (f : L → E) (δ : ℝ)
    (hnested : ∀ x y, (x ≤ y ∨ y ≤ x) → (inner ℂ (f x) (f y)).im = 0)
    (hdefect : ∀ x y, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ)
    (x y : L) :
    |(inner ℂ (f x) (f y)).im| ≤ min ‖f x‖ ‖f y‖ * δ := by
  have hone (a b : L) : |(inner ℂ (f a) (f b)).im| ≤ ‖f a‖ * δ := by
    rw [← imaginary_from_defect f hnested a b]
    calc
      _ ≤ ‖inner ℂ (f a) (f a + f b - f (a ⊓ b) - f (a ⊔ b))‖ :=
        Complex.abs_im_le_norm _
      _ ≤ ‖f a‖ * ‖f a + f b - f (a ⊓ b) - f (a ⊔ b)‖ := norm_inner_le_norm _ _
      _ ≤ ‖f a‖ * δ := mul_le_mul_of_nonneg_left (hdefect a b) (norm_nonneg _)
  have hx := hone x y
  have hy : |(inner ℂ (f x) (f y)).im| ≤ ‖f y‖ * δ := by
    have h := hone y x
    have hs : (inner ℂ (f y) (f x)).im = -(inner ℂ (f x) (f y)).im :=
      inner_im_symm (𝕜 := ℂ) (f y) (f x)
    simpa only [hs, abs_neg] using h
  by_cases hxy : ‖f x‖ ≤ ‖f y‖
  · rwa [min_eq_left hxy]
  · rwa [min_eq_right (le_of_not_ge hxy)]

/-- A common spectral-width norm bound gives the paper's bδ/2 estimate. -/
theorem imaginary_covariance_width_bound (f : L → E) (δ b : ℝ)
    (hnested : ∀ x y, (x ≤ y ∨ y ≤ x) → (inner ℂ (f x) (f y)).im = 0)
    (hdefect : ∀ x y, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ)
    (hwidth : ∀ x, ‖f x‖ ≤ b / 2) (x y : L) :
    |(inner ℂ (f x) (f y)).im| ≤ b / 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hdefect x y)
  exact (imaginary_covariance_bound f δ hnested hdefect x y).trans
    (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hwidth x)) hδ)

/-- The antisymmetric complex covariance is exactly twice its imaginary
part, so its norm obeys the corresponding expected-commutator estimate. -/
theorem antisymmetric_covariance_bound (f : L → E) (δ : ℝ)
    (hnested : ∀ x y, (x ≤ y ∨ y ≤ x) → (inner ℂ (f x) (f y)).im = 0)
    (hdefect : ∀ x y, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ)
    (x y : L) :
    ‖inner ℂ (f x) (f y) - inner ℂ (f y) (f x)‖ ≤
      2 * (min ‖f x‖ ‖f y‖ * δ) := by
  have he : inner ℂ (f x) (f y) - inner ℂ (f y) (f x) =
      (2 * (inner ℂ (f x) (f y)).im : ℝ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero]
      exact sub_eq_zero.mpr (inner_re_symm (𝕜 := ℂ) _ _)
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      have hs : (inner ℂ (f y) (f x)).im = -(inner ℂ (f x) (f y)).im :=
        inner_im_symm (𝕜 := ℂ) (f y) (f x)
      rw [hs]
      ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (imaginary_covariance_bound f δ hnested hdefect x y)
    (by norm_num)

end
end EntropyFluctuation.ImaginaryCovariance

end -- Palomar public export section
