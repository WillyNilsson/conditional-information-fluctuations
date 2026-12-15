module

public import EntropyFluctuation.SharpScalar

@[expose] public section

/-! Finite weighted Popoviciu inequality, proved directly for the spectral
probability weights used by information-vector norm bounds. -/
namespace EntropyFluctuation.SpectralWidth
open Finset
open scoped Classical
noncomputable section

/-- The sharper mean-dependent finite variance estimate. -/
theorem weighted_variance_bound {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hlo : ∀ i, a ≤ x i) (hhi : ∀ i, x i ≤ b) :
    ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 ≤
      (b - ∑ j, p j * x j) * ((∑ j, p j * x j) - a) := by
  have hpoint (i : ι) : x i ^ 2 ≤ (a + b) * x i - a * b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (hlo i)) (sub_nonneg.mpr (hhi i))]
  have hs : ∑ i, p i * x i ^ 2 ≤
      (a + b) * (∑ i, p i * x i) - a * b := by
    calc
      _ ≤ ∑ i, p i * ((a + b) * x i - a * b) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hp i))
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib]
        have he : (∑ i, p i * ((a + b) * x i)) =
            (a + b) * ∑ i, p i * x i := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          ring
        rw [he, ← sum_mul, hunit, one_mul]
  rw [EntropyFluctuation.Scalar.variance_identity p x hunit]
  nlinarith

/-- Popoviciu's sharp width-squared-over-four bound for arbitrary finite
probability weights, including zero weights and a zero-width interval. -/
theorem popoviciu {ι : Type*} [Fintype ι]
    (p x : ι → ℝ) (a b : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hlo : ∀ i, a ≤ x i) (hhi : ∀ i, x i ≤ b) :
    ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
  have h := weighted_variance_bound p x a b hp hunit hlo hhi
  nlinarith [sq_nonneg ((∑ j, p j * x j) - (b + a) / 2)]

/-- The corresponding norm conclusion, without any loss of a factor two. -/
theorem norm_le_half_width {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (p x : ι → ℝ) (a b : ℝ) (v : E)
    (hp : ∀ i, 0 ≤ p i) (hunit : ∑ i, p i = 1)
    (hab : a ≤ b) (hlo : ∀ i, a ≤ x i) (hhi : ∀ i, x i ≤ b)
    (hnorm : ‖v‖ ^ 2 = ∑ i, p i * (x i - ∑ j, p j * x j) ^ 2) :
    ‖v‖ ≤ (b - a) / 2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (sub_nonneg.mpr hab) (by norm_num))).mp
  rw [hnorm]
  exact popoviciu p x a b hp hunit hlo hhi

end
end EntropyFluctuation.SpectralWidth

end -- Palomar public export section
