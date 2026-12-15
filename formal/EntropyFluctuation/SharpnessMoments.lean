module

public import EntropyFluctuation.SharpnessLimits
public import EntropyFluctuation.ScalarMoments

@[expose] public section

namespace EntropyFluctuation.Sharpness
open Filter Finset
open scoped Topology
noncomputable section

def positiveMoment (r : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i : Option (Fin k), ∑ j : Option (Fin k),
    probability r i j * Real.exp (t * Real.log (likelihood r i j))

theorem positiveMoment_sub_one (r : ℝ) (k : ℕ) (t : ℝ) (hr : 0 < r) :
    positiveMoment r k t - 1 = ∑ i : Option (Fin k), ∑ j : Option (Fin k),
      probability r i j * (Real.exp (t * Real.log (likelihood r i j)) - 1) := by
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [probability_sum r k hr]
  rfl

namespace Analytic

def expSlope (x : ℝ) : ℝ := dslope Real.exp 0 x

theorem expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope, Real.deriv_exp]

theorem mul_expSlope (x : ℝ) : x * expSlope x = Real.exp x - 1 := by
  simpa [expSlope] using sub_smul_dslope Real.exp (0 : ℝ) x

theorem expSlope_continuous : ContinuousAt expSlope 0 := by
  exact continuousAt_dslope_same.mpr Real.differentiableAt_exp

def scaledExpOne (r t x : ℝ) : ℝ :=
  t * scaledLogOne r x * expSlope (t * x * scaledLogOne r x)

def scaledExpTwo (r t x : ℝ) : ℝ :=
  t * scaledLogTwo r x * expSlope (t * x^2 * scaledLogTwo r x)

def scaledPositiveExcess (r t x : ℝ) : ℝ :=
  r/denominator r x * (Real.exp (t * logZero r x) - 1) +
  2/denominator r x * scaledExpOne r t x +
  r/denominator r x * scaledExpTwo r t x

def positiveExcessLimit (r t : ℝ) : ℝ :=
  Real.exp (t * (2*Real.log r)) - 1 - t + t/r^2

theorem scaledPositiveExcess_zero (r t : ℝ) (hr : 0 < r) :
    scaledPositiveExcess r t 0 = positiveExcessLimit r t := by
  have hr0 := ne_of_gt hr
  simp only [scaledPositiveExcess, denominator_zero, logZero_zero r hr,
    scaledExpOne, scaledExpTwo, scaledLogOne, scaledLogTwo, zero_mul, mul_zero,
    zero_pow (by decide : 2 ≠ 0), logSlope_zero, expSlope_zero, mul_one,
    alpha_zero, beta_zero, positiveExcessLimit]
  field_simp
  ring

theorem scaledExpOne_continuous (r t : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledExpOne r t) 0 := by
  have hl := scaledLogOne_continuous r hr
  have hc : ContinuousAt (fun x : ℝ => t*x*scaledLogOne r x) 0 :=
    (continuousAt_const.mul continuousAt_id).mul hl
  have he : ContinuousAt (fun x : ℝ => expSlope (t*x*scaledLogOne r x)) 0 := by
    have h0 : ContinuousAt expSlope (t*(0 : ℝ)*scaledLogOne r 0) := by
      simpa using expSlope_continuous
    exact h0.comp (f := fun x : ℝ => t*x*scaledLogOne r x) hc
  exact (continuousAt_const.mul hl).mul he

theorem scaledExpTwo_continuous (r t : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledExpTwo r t) 0 := by
  have hl := scaledLogTwo_continuous r hr
  have hc : ContinuousAt (fun x : ℝ => t*x^2*scaledLogTwo r x) 0 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).mul hl
  have he : ContinuousAt (fun x : ℝ => expSlope (t*x^2*scaledLogTwo r x)) 0 := by
    have h0 : ContinuousAt expSlope (t*(0 : ℝ)^2*scaledLogTwo r 0) := by
      simpa using expSlope_continuous
    exact h0.comp (f := fun x : ℝ => t*x^2*scaledLogTwo r x) hc
  exact (continuousAt_const.mul hl).mul he

theorem scaledPositiveExcess_continuous (r t : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledPositiveExcess r t) 0 := by
  have hd := denominator_continuous r
  have hn : denominator r 0 ≠ 0 := by simpa [denominator] using ne_of_gt hr
  have he : ContinuousAt (fun x => Real.exp (t*logZero r x)-1) 0 :=
    (Real.continuous_exp.continuousAt.comp
      (f := fun x : ℝ => t*logZero r x)
      (continuousAt_const.mul (logZero_continuous r hr))).sub continuousAt_const
  exact (((continuousAt_const.div hd hn).mul he).add
    ((continuousAt_const.div hd hn).mul (scaledExpOne_continuous r t hr))).add
    ((continuousAt_const.div hd hn).mul (scaledExpTwo_continuous r t hr))

theorem positiveExcess_limit (r t : ℝ) (hr : 0 < r) :
    Tendsto (scaledPositiveExcess r t) (𝓝 0) (𝓝 (positiveExcessLimit r t)) := by
  simpa only [scaledPositiveExcess_zero r t hr] using
    (scaledPositiveExcess_continuous r t hr).tendsto

def rawPositiveExcess (r t x : ℝ) : ℝ :=
  (r*x^2)/denominator r x * (Real.exp (t*logZero r x)-1) +
  (2*x)/denominator r x *
    (Real.exp (t*Real.log (denominator r x/((1+r*x)*(r+x))))-1) +
  r/denominator r x *
    (Real.exp (t*Real.log (r*denominator r x/(r+x)^2))-1)

theorem rawPositiveExcess_eq (r t x : ℝ) (h1 : 1+r*x ≠ 0) (h2 : r+x ≠ 0) :
    rawPositiveExcess r t x = x^2 * scaledPositiveExcess r t x := by
  have he1 : Real.exp (t*(x*scaledLogOne r x))-1 = x*scaledExpOne r t x := by
    rw [← mul_expSlope]
    unfold scaledExpOne
    simp only [mul_assoc]
    ring
  have he2 : Real.exp (t*(x^2*scaledLogTwo r x))-1 = x^2*scaledExpTwo r t x := by
    rw [← mul_expSlope]
    unfold scaledExpTwo
    simp only [mul_assoc]
    ring
  unfold rawPositiveExcess scaledPositiveExcess
  rw [log_ratio_one r x h1 h2, log_ratio_two r x h2, he1, he2]
  ring

theorem exponentialCoefficient_eq_limit_ratio (r t : ℝ) (hr : 1 < r) :
    Scalar.exponentialCoefficient t (2*Real.log r) =
      positiveExcessLimit r t / informationLimit r := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hM : 2*Real.log r ≠ 0 := ne_of_gt (mul_pos (by norm_num) (Real.log_pos hr))
  have hi := ne_of_gt (informationLimit_pos r hr)
  rw [Scalar.exponential_coefficient_formula t _ hM, exp_neg_two_log r hr0]
  have hd : 1/r^2 - 1 + 2*Real.log r = informationLimit r := by
    unfold informationLimit
    ring
  rw [hd]
  apply (eq_div_iff hi).mpr
  rw [add_mul, div_mul_cancel₀ _ hi]
  unfold positiveExcessLimit informationLimit
  ring

theorem positive_ratio_nat_limit (r t : ℝ) (hr : 1 < r) :
    Tendsto (fun k : ℕ => scaledPositiveExcess r t (1/(k : ℝ)) /
        scaledInformation r (1/(k : ℝ)))
      atTop (𝓝 (Scalar.exponentialCoefficient t (2*Real.log r))) := by
  rw [exponentialCoefficient_eq_limit_ratio r t hr]
  exact ((positiveExcess_limit r t (lt_trans zero_lt_one hr)).div
    (information_limit r (lt_trans zero_lt_one hr))
    (ne_of_gt (informationLimit_pos r hr))).comp reciprocal_nat_limit

end Analytic

theorem positiveMoment_eq_raw (r : ℝ) (k : ℕ) (t : ℝ) (hr : 0 < r) (hk : 0 < k) :
    positiveMoment r k t - 1 = Analytic.rawPositiveExcess r t (1/(k : ℝ)) := by
  obtain ⟨hw0,hw1,hw2,hR0,hR1,hR2⟩ := reciprocal_parameters r k hr hk
  rw [positiveMoment_sub_one r k t hr]
  rw [sum_three_classes r k hr (fun x => Real.exp (t*Real.log x)-1)]
  unfold Analytic.rawPositiveExcess Analytic.logZero
  rw [← hR0, ← hR1, ← hR2, ← hw0, ← hw1, ← hw2]

theorem positiveMoment_eq_scaled (r : ℝ) (k : ℕ) (t : ℝ) (hr : 0 < r) (hk : 0 < k) :
    positiveMoment r k t - 1 =
      (1/(k : ℝ))^2 * Analytic.scaledPositiveExcess r t (1/(k : ℝ)) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [positiveMoment_eq_raw r k t hr hk, Analytic.rawPositiveExcess_eq]
  all_goals positivity

/-- Positive Petz-order coefficient optimality for the actual normalized
strictly positive table, with both its marginals computed from that table. -/
theorem positiveMoment_ratio_limit (r t : ℝ) (hr : 1 < r) :
    Tendsto (fun k : ℕ => (positiveMoment r k t - 1) / information r k)
      atTop (𝓝 (Scalar.exponentialCoefficient t (2*Real.log r))) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  apply (Analytic.positive_ratio_nat_limit r t hr).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hx : (1/(k : ℝ))^2 ≠ 0 := by positivity
  rw [positiveMoment_eq_scaled r k t hr0 hk, information_eq_scaled r k hr0 hk]
  exact (mul_div_mul_left _ _ hx).symm

theorem exists_positiveMoment_violation (r t c : ℝ) (hr : 1 < r)
    (hc : c < Scalar.exponentialCoefficient t (2*Real.log r)) :
    ∃ k : ℕ, 0 < k ∧ 1 + c * information r k < positiveMoment r k t := by
  have hratio := (positiveMoment_ratio_limit r t hr).eventually_const_lt hc
  have hpos := information_eventually_pos r hr
  have h := hratio.and (hpos.and (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨k, hk.2.2, ?_⟩
  have hlt := (lt_div_iff₀ hk.2.1).mp hk.1
  linarith

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
