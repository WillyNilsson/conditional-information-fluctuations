module

public import EntropyFluctuation.Sharpness
public import EntropyFluctuation.SharpnessAnalytic

@[expose] public section

namespace EntropyFluctuation.Sharpness
open Filter
open scoped Topology
noncomputable section

theorem reciprocal_parameters (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    let x := 1/(k : ℝ)
    (r/normalizer r k = (r*x^2)/Analytic.denominator r x) ∧
    ((2*k)/normalizer r k = (2*x)/Analytic.denominator r x) ∧
    ((r*(k : ℝ)^2)/normalizer r k = r/Analytic.denominator r x) ∧
    (r*normalizer r k/(r+k)^2 =
      r*Analytic.denominator r x/(1+r*x)^2) ∧
    (normalizer r k/((r+k)*(1+r*k)) =
      Analytic.denominator r x/((1+r*x)*(r+x))) ∧
    (r*normalizer r k/(1+r*k)^2 =
      r*Analytic.denominator r x/(r+x)^2) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
  have hn := ne_of_gt (normalizer_pos r k hr)
  have ha : r+(k : ℝ) ≠ 0 := by positivity
  have hb : 1+r*(k : ℝ) ≠ 0 := by positivity
  have hc : 1+r*(1/(k : ℝ)) ≠ 0 := by positivity
  have hd : r+1/(k : ℝ) ≠ 0 := by positivity
  have he : Analytic.denominator r (1/(k : ℝ)) ≠ 0 := by
    unfold Analytic.denominator
    positivity
  dsimp
  repeat' constructor
  all_goals
    unfold normalizer Analytic.denominator at *
    field_simp
  all_goals ring

theorem information_eq_raw (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    information r k = Analytic.rawInformation r (1/(k : ℝ)) := by
  obtain ⟨hw0,hw1,hw2,hR0,hR1,hR2⟩ := reciprocal_parameters r k hr hk
  unfold information
  rw [sum_three_classes r k hr Real.log]
  unfold Analytic.rawInformation Analytic.logZero
  rw [← hR0, ← hR1, ← hR2, ← hw0, ← hw1, ← hw2]

theorem secondMoment_eq_raw (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    secondMoment r k = Analytic.rawSecond r (1/(k : ℝ)) := by
  obtain ⟨hw0,hw1,hw2,hR0,hR1,hR2⟩ := reciprocal_parameters r k hr hk
  unfold secondMoment
  rw [sum_three_classes r k hr (fun x => (Real.log x)^2)]
  unfold Analytic.rawSecond Analytic.logZero
  rw [← hR0, ← hR1, ← hR2, ← hw0, ← hw1, ← hw2]

theorem information_eq_scaled (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    information r k = (1/(k : ℝ))^2 * Analytic.scaledInformation r (1/(k : ℝ)) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [information_eq_raw r k hr hk, Analytic.rawInformation_eq]
  all_goals positivity

theorem secondMoment_eq_scaled (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    secondMoment r k = (1/(k : ℝ))^2 * Analytic.scaledSecond r (1/(k : ℝ)) := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [secondMoment_eq_raw r k hr hk, Analytic.rawSecond_eq]
  all_goals positivity

theorem scaled_information_eq (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (k : ℝ)^2 * information r k = Analytic.scaledInformation r (1/(k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  rw [information_eq_scaled r k hr hk]
  field_simp

theorem scaled_second_eq (r : ℝ) (k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (k : ℝ)^2 * secondMoment r k = Analytic.scaledSecond r (1/(k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  rw [secondMoment_eq_scaled r k hr hk]
  field_simp

/-- The first sharpness limit is proved for the actual finite distribution
and its actual row/column marginals. -/
theorem scaled_information_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * information r k)
      atTop (𝓝 (2*Real.log r-1+1/r^2)) := by
  apply (Analytic.scaled_information_nat_limit r hr).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (scaled_information_eq r k hr hk).symm

/-- The second sharpness limit, with no asymptotic assumption in the input. -/
theorem scaled_second_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * secondMoment r k)
      atTop (𝓝 ((2*Real.log r)^2)) := by
  apply (Analytic.scaled_second_nat_limit r hr).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (scaled_second_eq r k hr hk).symm

theorem information_tends_zero (r : ℝ) (hr : 0 < r) :
    Tendsto (information r) atTop (𝓝 0) := by
  have h := (Analytic.reciprocal_nat_limit.pow 2).mul
    (Analytic.scaled_information_nat_limit r hr)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  exact (information_eq_scaled r k hr hk).symm

theorem moment_ratio_limit (r : ℝ) (hr : 1 < r) :
    Tendsto (fun k : ℕ => secondMoment r k / information r k)
      atTop (𝓝 (Scalar.coefficient (2*Real.log r))) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  apply (Analytic.ratio_nat_limit r hr).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hx : (1/(k : ℝ))^2 ≠ 0 := by positivity
  rw [secondMoment_eq_scaled r k hr0 hk, information_eq_scaled r k hr0 hk]
  exact (mul_div_mul_left _ _ hx).symm

theorem variance_ratio_limit (r : ℝ) (hr : 1 < r) :
    Tendsto (fun k : ℕ => variance r k / information r k)
      atTop (𝓝 (Scalar.coefficient (2*Real.log r))) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have h := (moment_ratio_limit r hr).sub (information_tends_zero r hr0)
  simp only [sub_zero] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun k => by
    dsimp only
    rw [variance_eq r k hr0]
    by_cases hi : information r k = 0
    · simp [hi]
    · field_simp

/-- No coefficient smaller than kappa(2 log r) can bound the actual table
family. This is the lower-bound half of full dimension-uniform optimality. -/
theorem coefficient_necessary (r c : ℝ) (hr : 1 < r)
    (hbound : ∀ k : ℕ, secondMoment r k ≤ c * information r k) :
    Scalar.coefficient (2*Real.log r) ≤ c := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hi := scaled_information_limit r hr0
  have hq := scaled_second_limit r hr0
  have hh : (2*Real.log r)^2 ≤ c * Analytic.informationLimit r := by
    apply le_of_tendsto_of_tendsto' hq (hi.const_mul c)
    intro k
    nlinarith [mul_le_mul_of_nonneg_left (hbound k) (sq_nonneg (k : ℝ))]
  rw [Analytic.coefficient_eq_limit_ratio r hr]
  exact (div_le_iff₀ (Analytic.informationLimit_pos r hr)).mpr hh

theorem information_eventually_pos (r : ℝ) (hr : 1 < r) :
    ∀ᶠ k : ℕ in atTop, 0 < information r k := by
  have h := (scaled_information_limit r (lt_trans zero_lt_one hr)).eventually_const_lt
    (Analytic.informationLimit_pos r hr)
  filter_upwards [h] with k hk
  exact pos_of_mul_pos_right hk (sq_nonneg (k : ℝ))

theorem scaled_variance_limit (r : ℝ) (hr : 0 < r) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * variance r k)
      atTop (𝓝 ((2*Real.log r)^2)) := by
  have h := (scaled_second_limit r hr).sub
    ((scaled_information_limit r hr).mul (information_tends_zero r hr))
  simp only [mul_zero, sub_zero] at h
  convert h using 1
  ext k
  rw [variance_eq r k hr]
  ring

/-- Every smaller coefficient fails on a faithful table of finite dimension. -/
theorem exists_secondMoment_violation (r c : ℝ) (hr : 1 < r)
    (hc : c < Scalar.coefficient (2*Real.log r)) :
    ∃ k : ℕ, 0 < k ∧ c * information r k < secondMoment r k := by
  have hratio := (moment_ratio_limit r hr).eventually_const_lt hc
  have hpos := information_eventually_pos r hr
  have h := hratio.and (hpos.and (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨k, hk⟩ := h.exists
  exact ⟨k, hk.2.2, (lt_div_iff₀ hk.2.1).mp hk.1⟩

/-- The same optimal coefficient is forced by the centered variance. -/
theorem exists_variance_violation (r c : ℝ) (hr : 1 < r)
    (hc : c < Scalar.coefficient (2*Real.log r)) :
    ∃ k : ℕ, 0 < k ∧ c * information r k < variance r k := by
  have hratio := (variance_ratio_limit r hr).eventually_const_lt hc
  have hpos := information_eventually_pos r hr
  have h := hratio.and (hpos.and (eventually_ge_atTop (1 : ℕ)))
  obtain ⟨k, hk⟩ := h.exists
  exact ⟨k, hk.2.2, (lt_div_iff₀ hk.2.1).mp hk.1⟩

theorem moment_ratio_limit_exp (b : ℝ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => secondMoment (Real.exp b) k / information (Real.exp b) k)
      atTop (𝓝 (Scalar.coefficient (2*b))) := by
  simpa only [Real.log_exp] using
    moment_ratio_limit (Real.exp b) (Real.one_lt_exp_iff.mpr hb)

theorem variance_ratio_limit_exp (b : ℝ) (hb : 0 < b) :
    Tendsto (fun k : ℕ => variance (Real.exp b) k / information (Real.exp b) k)
      atTop (𝓝 (Scalar.coefficient (2*b))) := by
  simpa only [Real.log_exp] using
    variance_ratio_limit (Real.exp b) (Real.one_lt_exp_iff.mpr hb)

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
