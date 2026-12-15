module

public import EntropyFluctuation.MatrixSpectrum

@[expose] public section

namespace EntropyFluctuation.Scalar
open Finset MeasureTheory
noncomputable section

/-- The remainder kernel is strictly decreasing, so a nonzero likelihood
value below the endpoint has a strictly better quadratic comparison. -/
theorem kernel_strictAnti : StrictAnti kernel := by
  intro x y hxy
  unfold kernel
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1)
    (show Continuous (fun s : ℝ => (1-s)*Real.exp (-y*s)) by fun_prop).continuousOn
    (show Continuous (fun s : ℝ => (1-s)*Real.exp (-x*s)) by fun_prop).continuousOn
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) hs.1.le]
  · refine ⟨1/2, by norm_num, ?_⟩
    apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℝ) < 1-1/2)
    apply Real.exp_lt_exp.mpr
    linarith

theorem sharp_scalar_bound_strict (M x : ℝ) (hx : x < M) (hx0 : x ≠ 0) :
    x^2 < coefficient M * remainder x := by
  unfold coefficient
  rw [one_div_mul_eq_div]
  apply (lt_div_iff₀ (kernel_positive M)).mpr
  rw [remainder_eq_square_mul_kernel]
  exact mul_lt_mul_of_pos_left (kernel_strictAnti hx) (sq_pos_of_ne_zero hx0)

private theorem sum_weighted_remainder {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ) (hunit : ∑ i, w i = 1) :
    (∑ i, w i * (coefficient M * remainder (U i))) = coefficient M *
      ((∑ i, w i * U i) + (∑ i, w i * Real.exp (-U i)) - 1) := by
  have he (i : I) : w i * (coefficient M * remainder (U i)) =
      coefficient M * (w i * U i + w i * Real.exp (-U i) - w i) := by
    unfold remainder
    ring
  simp only [he, ← mul_sum, sum_sub_distrib, sum_add_distrib, hunit]

private theorem laplace_lt_one_of_nonnegative_support {I : Type*} [Fintype I]
    (w U : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hsupp : ∀ i, 0 < w i → 0 ≤ U i) (hmean : 0 < ∑ i, w i * U i) :
    (∑ i, w i * Real.exp (-U i)) < 1 := by
  have hpos : ∃ i, 0 < w i * U i := by
    by_contra hc
    push Not at hc
    have hnon := sum_nonpos (fun i (_ : i ∈ (univ : Finset I)) => hc i)
    linarith
  obtain ⟨i,hi⟩ := hpos
  have hui : 0 < U i := pos_of_mul_pos_right hi (hw i)
  have hwi : 0 < w i := pos_of_mul_pos_left hi hui.le
  rw [← hunit]
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hwj : w j = 0
    · simp [hwj]
    · have hwjpos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hwj)
      have he : Real.exp (-U j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hsupp j hwjpos])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left he (hw j)
  · refine ⟨i,mem_univ i,?_⟩
    have he : Real.exp (-U i) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left he hwi

/-- In a finite exponential law with positive information mean, the sharp
dimension-uniform coefficient is never attained.  Zero weights are allowed. -/
theorem sharp_second_moment_bound_strict {I : Type*} [Fintype I]
    (w U : I → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M)
    (hmean : 0 < ∑ i, w i * U i) :
    ∑ i, w i * U i^2 < coefficient M * ∑ i, w i * U i := by
  by_cases hn : ∃ i, 0 < w i ∧ U i < 0
  · obtain ⟨i,hwi,hui⟩ := hn
    have hs : (∑ j, w j * U j^2) <
        ∑ j, w j * (coefficient M * remainder (U j)) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left (sharp_scalar_bound M (U j) (hupper j)) (hw j)
      · exact ⟨i,mem_univ i,mul_lt_mul_of_pos_left
          (sharp_scalar_bound_strict M (U i) (lt_of_lt_of_le hui hM) (ne_of_lt hui)) hwi⟩
    rw [sum_weighted_remainder w U M hunit] at hs
    exact hs.trans_le (mul_le_mul_of_nonneg_left (by linarith) (coefficient_positive M).le)
  · push Not at hn
    have hz := laplace_lt_one_of_nonnegative_support w U hw hunit hn hmean
    exact (second_moment_with_laplace_mass w U M hw hunit hupper).trans_lt
      (mul_lt_mul_of_pos_left (by linarith) (coefficient_positive M))

theorem exponentialRatio_pos (t M : ℝ) (ht : 0 < t) : 0 < exponentialRatio t M := by
  unfold exponentialRatio
  exact div_pos (mul_pos (sq_pos_of_pos ht) (kernel_positive _)) (kernel_positive _)

theorem positive_exponential_pointwise_strict (t M x : ℝ) (ht : 0 < t)
    (hx : x < M) (hx0 : x ≠ 0) :
    Real.exp (t*x) < 1 + t*x + exponentialRatio t M * remainder x := by
  have hg : kernel (-t*x) ≤ kernel (-t*M) :=
    kernel_antitone (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hx.le)])
  have hq := mul_le_mul_of_nonneg_left hg (sq_nonneg (-t*x))
  have hs := mul_lt_mul_of_pos_left (sharp_scalar_bound_strict M x hx hx0)
    (mul_pos (sq_pos_of_pos ht) (kernel_positive (-t*M)))
  have he : (t^2*kernel (-t*M)) * (coefficient M * remainder x) =
      exponentialRatio t M * remainder x := by
    unfold exponentialRatio coefficient
    ring
  rw [he] at hs
  have hr : remainder (-t*x) < exponentialRatio t M * remainder x := by
    rw [remainder_eq_square_mul_kernel]
    nlinarith only [hq,hs]
  unfold remainder at hr
  simp only [neg_mul, neg_neg] at hr
  unfold remainder
  linarith

theorem sharp_positive_exponential_moment_bound_strict {I : Type*} [Fintype I]
    (w U : I → ℝ) (t M : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hunit : ∑ i, w i = 1)
    (hlaplace : ∑ i, w i * Real.exp (-U i) ≤ 1) (hupper : ∀ i, U i ≤ M)
    (hmean : 0 < ∑ i, w i * U i) :
    ∑ i, w i * Real.exp (t*U i) <
      1 + exponentialCoefficient t M * ∑ i, w i * U i := by
  by_cases hn : ∃ i, 0 < w i ∧ U i < 0
  · obtain ⟨i,hwi,hui⟩ := hn
    have hs : (∑ j, w j * Real.exp (t*U j)) <
        ∑ j, w j * (1+t*U j+exponentialRatio t M*remainder (U j)) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left
          (positive_exponential_pointwise t M (U j) ht.le (hupper j)) (hw j)
      · exact ⟨i,mem_univ i,mul_lt_mul_of_pos_left
          (positive_exponential_pointwise_strict t M (U i) ht
            (lt_of_lt_of_le hui hM) (ne_of_lt hui)) hwi⟩
    have hr : (∑ j, w j * remainder (U j)) =
        (∑ j, w j * U j) + (∑ j, w j * Real.exp (-U j)) - 1 := by
      simp only [remainder, mul_add, mul_sub, mul_one, sum_add_distrib,
        sum_sub_distrib, hunit]
      ring
    have he : (∑ j, w j * (1+t*U j+exponentialRatio t M*remainder (U j))) =
        1 + exponentialCoefficient t M * (∑ j, w j * U j) +
          exponentialRatio t M * ((∑ j, w j * Real.exp (-U j))-1) := by
      have hi (j : I) : w j * (1+t*U j+exponentialRatio t M*remainder (U j)) =
          w j + t*(w j*U j)+exponentialRatio t M*(w j*remainder (U j)) := by ring
      simp only [hi, sum_add_distrib, ← mul_sum, hunit, hr]
      unfold exponentialCoefficient
      ring
    rw [he] at hs
    have he0 := mul_nonpos_of_nonneg_of_nonpos (exponentialRatio_pos t M ht).le
      (sub_nonpos.mpr hlaplace)
    linarith
  · push Not at hn
    have hz := laplace_lt_one_of_nonnegative_support w U hw hunit hn hmean
    have hs := positive_moment_with_laplace_mass w U t M ht.le hw hunit hupper
    have he0 := mul_neg_of_pos_of_neg (exponentialRatio_pos t M ht) (sub_neg.mpr hz)
    linarith

end
end EntropyFluctuation.Scalar

namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem spectral_second_moment_bound_strict {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (R : ℝ) (hR : 0 ≤ R)
    (htraceH : (NormedSpace.exp H).trace.re = 1)
    (htraceK : (NormedSpace.exp K).trace.re ≤ 1)
    (hupper : ∀ i j, hH.eigenvalues i - hK.eigenvalues j ≤ R)
    (hmean : 0 < mean H K) :
    (NormedSpace.exp H * (H-K)^2).trace.re < Scalar.coefficient R * mean H K := by
  have hs := Scalar.sharp_second_moment_bound_strict
    (spectralWeight hH hK) (spectralValue hH hK) R hR
    (spectralWeight_nonneg hH hK)
    ((spectralWeight_sum hH hK).trans htraceH)
    ((spectral_likelihood_normalization hH hK).trans_le htraceK)
    (fun ij => hupper ij.1 ij.2)
    (by simpa only [spectral_first_moment hH hK, mean] using hmean)
  rw [spectral_second_moment hH hK, spectral_first_moment hH hK] at hs
  exact hs

theorem spectral_petz_moment_bound_strict {H K : Matrix n n ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (t R : ℝ) (ht : 0 < t) (hR : 0 ≤ R)
    (htraceH : (NormedSpace.exp H).trace.re = 1)
    (htraceK : (NormedSpace.exp K).trace.re ≤ 1)
    (hupper : ∀ i j, hH.eigenvalues i - hK.eigenvalues j ≤ R)
    (hmean : 0 < mean H K) :
    (((NormedSpace.exp H)^(1+t)) * ((NormedSpace.exp K)^(-t))).trace.re <
      1 + Scalar.exponentialCoefficient t R * mean H K := by
  have hs := Scalar.sharp_positive_exponential_moment_bound_strict
    (spectralWeight hH hK) (spectralValue hH hK) t R ht hR
    (spectralWeight_nonneg hH hK)
    ((spectralWeight_sum hH hK).trans htraceH)
    ((spectral_likelihood_normalization hH hK).trans_le htraceK)
    (fun ij => hupper ij.1 ij.2)
    (by simpa only [spectral_first_moment hH hK, mean] using hmean)
  rw [← petz_moment_eq_spectral hH hK t, spectral_first_moment hH hK] at hs
  exact hs

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
