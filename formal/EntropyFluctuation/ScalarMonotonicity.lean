module

public import EntropyFluctuation.ScalarMoments

@[expose] public section

namespace EntropyFluctuation.Scalar
noncomputable section

/-- Enlarging the allowed upper information value can only enlarge the
optimal quadratic coefficient. -/
theorem coefficient_monotone : Monotone coefficient := by
  intro x y hxy
  exact one_div_le_one_div_of_le (kernel_positive y) (kernel_antitone hxy)

/-- The positive-moment coefficient is also monotone in the upper endpoint. -/
theorem exponentialCoefficient_monotone (t : ℝ) (ht : 0 ≤ t) :
    Monotone (exponentialCoefficient t) := by
  intro x y hxy
  unfold exponentialCoefficient exponentialRatio
  apply add_le_add le_rfl
  apply div_le_div₀
  · exact mul_nonneg (sq_nonneg t) (kernel_positive (-t*y)).le
  · exact mul_le_mul_of_nonneg_left (kernel_antitone (by nlinarith)) (sq_nonneg t)
  · exact kernel_positive y
  · exact kernel_antitone hxy

end
end EntropyFluctuation.Scalar

end -- Palomar public export section
