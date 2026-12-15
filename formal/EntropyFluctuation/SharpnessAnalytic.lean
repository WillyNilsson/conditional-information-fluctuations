module

public import EntropyFluctuation.SharpScalar
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace EntropyFluctuation.Sharpness.Analytic
open Filter
open scoped Topology
noncomputable section

/-- Continuous divided logarithmic slope; no limit is assumed. -/
def logSlope (x : ℝ) : ℝ := dslope Real.log 1 (1 + x)

theorem logSlope_zero : logSlope 0 = 1 := by
  simp [logSlope, Real.deriv_log]

theorem mul_logSlope (x : ℝ) : x * logSlope x = Real.log (1 + x) := by
  simpa [logSlope] using sub_smul_dslope Real.log (1 : ℝ) (1 + x)

theorem logSlope_continuous : ContinuousAt logSlope 0 := by
  unfold logSlope
  have h : ContinuousAt (dslope Real.log (1 : ℝ)) 1 :=
    continuousAt_dslope_same.mpr (Real.differentiableAt_log (by norm_num))
  exact h.comp_of_eq
    (f := fun x : ℝ => 1 + x)
    (show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop) (by norm_num)

def denominator (r x : ℝ) : ℝ := r + 2*x + r*x^2
def alpha (r x : ℝ) : ℝ := -(r^2-1) / ((1+r*x)*(r+x))
def beta (r x : ℝ) : ℝ := (r^2-1) / (r+x)^2
def logZero (r x : ℝ) : ℝ := Real.log (r*denominator r x/(1+r*x)^2)
def scaledLogOne (r x : ℝ) : ℝ := alpha r x * logSlope (x*alpha r x)
def scaledLogTwo (r x : ℝ) : ℝ := beta r x * logSlope (x^2*beta r x)

def scaledInformation (r x : ℝ) : ℝ :=
  r/denominator r x * logZero r x +
  2/denominator r x * scaledLogOne r x +
  r/denominator r x * scaledLogTwo r x

def scaledSecond (r x : ℝ) : ℝ :=
  r/denominator r x * (logZero r x)^2 +
  (2*x)/denominator r x * (scaledLogOne r x)^2 +
  (r*x^2)/denominator r x * (scaledLogTwo r x)^2

def informationLimit (r : ℝ) : ℝ := 2*Real.log r-1+1/r^2

theorem denominator_zero (r : ℝ) : denominator r 0 = r := by
  simp [denominator]

theorem alpha_zero (r : ℝ) : alpha r 0 = -(r^2-1)/r := by
  simp [alpha]

theorem beta_zero (r : ℝ) : beta r 0 = (r^2-1)/r^2 := by
  simp [beta]

theorem logZero_zero (r : ℝ) (hr : 0 < r) : logZero r 0 = 2*Real.log r := by
  simp only [logZero, denominator_zero, mul_zero, add_zero, one_pow, div_one]
  rw [Real.log_mul (ne_of_gt hr) (ne_of_gt hr)]
  ring

theorem scaledInformation_zero (r : ℝ) (hr : 0 < r) :
    scaledInformation r 0 = informationLimit r := by
  have hr0 := ne_of_gt hr
  simp only [scaledInformation, denominator_zero, logZero_zero r hr,
    scaledLogOne, scaledLogTwo, zero_mul, zero_pow (by decide : 2 ≠ 0),
    logSlope_zero, mul_one, alpha_zero, beta_zero, informationLimit]
  field_simp
  ring

theorem scaledSecond_zero (r : ℝ) (hr : 0 < r) :
    scaledSecond r 0 = (2*Real.log r)^2 := by
  simp [scaledSecond, denominator_zero, logZero_zero r hr, ne_of_gt hr]

theorem denominator_continuous (r : ℝ) : ContinuousAt (denominator r) 0 := by
  unfold denominator
  fun_prop

theorem alpha_continuous (r : ℝ) (hr : 0 < r) : ContinuousAt (alpha r) 0 := by
  unfold alpha
  fun_prop (disch := simpa using ne_of_gt hr)

theorem beta_continuous (r : ℝ) (hr : 0 < r) : ContinuousAt (beta r) 0 := by
  unfold beta
  fun_prop (disch := simpa using pow_ne_zero 2 (ne_of_gt hr))

theorem logZero_continuous (r : ℝ) (hr : 0 < r) : ContinuousAt (logZero r) 0 := by
  unfold logZero denominator
  fun_prop (disch := simp <;> positivity)

theorem scaledLogOne_continuous (r : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledLogOne r) 0 := by
  have hc : ContinuousAt (fun x : ℝ => x*alpha r x) 0 :=
    continuousAt_id.mul (alpha_continuous r hr)
  have hl : ContinuousAt (fun x : ℝ => logSlope (x*alpha r x)) 0 := by
    have h0 : ContinuousAt logSlope ((0 : ℝ)*alpha r 0) := by
      simpa using logSlope_continuous
    exact h0.comp (f := fun x : ℝ => x*alpha r x) hc
  exact (alpha_continuous r hr).mul hl

theorem scaledLogTwo_continuous (r : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledLogTwo r) 0 := by
  have hc : ContinuousAt (fun x : ℝ => x^2*beta r x) 0 :=
    (continuousAt_id.pow 2).mul (beta_continuous r hr)
  have hl : ContinuousAt (fun x : ℝ => logSlope (x^2*beta r x)) 0 := by
    have h0 : ContinuousAt logSlope ((0 : ℝ)^2*beta r 0) := by
      simpa using logSlope_continuous
    exact h0.comp (f := fun x : ℝ => x^2*beta r x) hc
  exact (beta_continuous r hr).mul hl

theorem scaledInformation_continuous (r : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledInformation r) 0 := by
  have hd := denominator_continuous r
  have hn : denominator r 0 ≠ 0 := by simpa [denominator] using ne_of_gt hr
  exact (((continuousAt_const.div hd hn).mul (logZero_continuous r hr)).add
    ((continuousAt_const.div hd hn).mul (scaledLogOne_continuous r hr))).add
    ((continuousAt_const.div hd hn).mul (scaledLogTwo_continuous r hr))

theorem scaledSecond_continuous (r : ℝ) (hr : 0 < r) :
    ContinuousAt (scaledSecond r) 0 := by
  have hd := denominator_continuous r
  have hn : denominator r 0 ≠ 0 := by simpa [denominator] using ne_of_gt hr
  exact (((continuousAt_const.div hd hn).mul ((logZero_continuous r hr).pow 2)).add
    (((continuousAt_const.mul continuousAt_id).div hd hn).mul
      ((scaledLogOne_continuous r hr).pow 2))).add
    (((continuousAt_const.mul (continuousAt_id.pow 2)).div hd hn).mul
      ((scaledLogTwo_continuous r hr).pow 2))

theorem information_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (scaledInformation r) (𝓝 0) (𝓝 (informationLimit r)) := by
  simpa only [scaledInformation_zero r hr] using (scaledInformation_continuous r hr).tendsto

theorem second_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (scaledSecond r) (𝓝 0) (𝓝 ((2*Real.log r)^2)) := by
  simpa only [scaledSecond_zero r hr] using (scaledSecond_continuous r hr).tendsto

def rawInformation (r x : ℝ) : ℝ :=
  (r*x^2)/denominator r x * logZero r x +
  (2*x)/denominator r x *
    Real.log (denominator r x/((1+r*x)*(r+x))) +
  r/denominator r x * Real.log (r*denominator r x/(r+x)^2)

def rawSecond (r x : ℝ) : ℝ :=
  (r*x^2)/denominator r x * (logZero r x)^2 +
  (2*x)/denominator r x *
    (Real.log (denominator r x/((1+r*x)*(r+x))))^2 +
  r/denominator r x * (Real.log (r*denominator r x/(r+x)^2))^2

theorem ratio_one (r x : ℝ) (h1 : 1+r*x ≠ 0) (h2 : r+x ≠ 0) :
    denominator r x/((1+r*x)*(r+x)) = 1+x*alpha r x := by
  unfold denominator alpha
  field_simp
  ring

theorem ratio_two (r x : ℝ) (h2 : r+x ≠ 0) :
    r*denominator r x/(r+x)^2 = 1+x^2*beta r x := by
  unfold denominator beta
  field_simp
  ring

theorem log_ratio_one (r x : ℝ) (h1 : 1+r*x ≠ 0) (h2 : r+x ≠ 0) :
    Real.log (denominator r x/((1+r*x)*(r+x))) = x*scaledLogOne r x := by
  rw [ratio_one r x h1 h2, ← mul_logSlope]
  unfold scaledLogOne
  ring

theorem log_ratio_two (r x : ℝ) (h2 : r+x ≠ 0) :
    Real.log (r*denominator r x/(r+x)^2) = x^2*scaledLogTwo r x := by
  rw [ratio_two r x h2, ← mul_logSlope]
  unfold scaledLogTwo
  ring

theorem rawInformation_eq (r x : ℝ) (h1 : 1+r*x ≠ 0) (h2 : r+x ≠ 0) :
    rawInformation r x = x^2 * scaledInformation r x := by
  unfold rawInformation scaledInformation
  rw [log_ratio_one r x h1 h2, log_ratio_two r x h2]
  ring

theorem rawSecond_eq (r x : ℝ) (h1 : 1+r*x ≠ 0) (h2 : r+x ≠ 0) :
    rawSecond r x = x^2 * scaledSecond r x := by
  unfold rawSecond scaledSecond
  rw [log_ratio_one r x h1 h2, log_ratio_two r x h2]
  ring

theorem exp_two_log (r : ℝ) (hr : 0 < r) :
    Real.exp (2*Real.log r) = r^2 := by
  rw [two_mul, Real.exp_add, Real.exp_log hr]
  ring

theorem exp_neg_two_log (r : ℝ) (hr : 0 < r) :
    Real.exp (-(2*Real.log r)) = 1/r^2 := by
  rw [Real.exp_neg, exp_two_log r hr]
  simp [one_div]

theorem informationLimit_eq_remainder (r : ℝ) (hr : 0 < r) :
    informationLimit r = Scalar.remainder (2*Real.log r) := by
  simp only [informationLimit, Scalar.remainder, exp_neg_two_log r hr]
  ring

theorem informationLimit_pos (r : ℝ) (hr : 1 < r) :
    0 < informationLimit r := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hl : 0 < 2*Real.log r := mul_pos (by norm_num) (Real.log_pos hr)
  rw [informationLimit_eq_remainder r hr0, Scalar.remainder_eq_square_mul_kernel]
  exact mul_pos (sq_pos_of_ne_zero (ne_of_gt hl)) (Scalar.kernel_positive _)

theorem coefficient_eq_limit_ratio (r : ℝ) (hr : 1 < r) :
    Scalar.coefficient (2*Real.log r) = (2*Real.log r)^2 / informationLimit r := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hl : 2*Real.log r ≠ 0 := ne_of_gt (mul_pos (by norm_num) (Real.log_pos hr))
  rw [Scalar.coefficient_formula _ hl, ← Scalar.remainder,
    ← informationLimit_eq_remainder r hr0]

theorem ratio_limit (r : ℝ) (hr : 1 < r) :
    Tendsto (fun x : ℝ => scaledSecond r x / scaledInformation r x)
      (𝓝 0) (𝓝 (Scalar.coefficient (2*Real.log r))) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  rw [coefficient_eq_limit_ratio r hr]
  exact (second_limit r hr0).div (information_limit r hr0)
    (ne_of_gt (informationLimit_pos r hr))

theorem reciprocal_nat_limit :
    Tendsto (fun k : ℕ => 1/(k : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

theorem scaled_information_nat_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => scaledInformation r (1/(k : ℝ)))
      atTop (𝓝 (informationLimit r)) :=
  (information_limit r hr).comp reciprocal_nat_limit

theorem scaled_second_nat_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => scaledSecond r (1/(k : ℝ)))
      atTop (𝓝 ((2*Real.log r)^2)) :=
  (second_limit r hr).comp reciprocal_nat_limit

theorem ratio_nat_limit (r : ℝ) (hr : 1 < r) :
    Tendsto (fun k : ℕ => scaledSecond r (1/(k : ℝ)) /
      scaledInformation r (1/(k : ℝ))) atTop
      (𝓝 (Scalar.coefficient (2*Real.log r))) :=
  (ratio_limit r hr).comp reciprocal_nat_limit

end
end EntropyFluctuation.Sharpness.Analytic

end -- Palomar public export section
