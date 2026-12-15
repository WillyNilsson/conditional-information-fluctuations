module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The entropy of a squared singular value is continuously differentiable

The scalar function -x² log(x²) has a continuous derivative even at zero.
Adding x⁴+2x² makes it globally convex, supplying the trace tangent argument
without excluding zero eigenvalues or assuming a spectral gap.
-/

namespace EntropyFluctuation.EntropySquare
open Filter Set
open scoped Topology
noncomputable section

def value (x : ℝ) : ℝ := -(x^2)*Real.log (x^2)
def slope (x : ℝ) : ℝ := -4*(x*Real.log x)-2*x

theorem value_eq (x : ℝ) : value x = -2*x*(x*Real.log x) := by
  simp only [value,Real.log_pow]
  ring

theorem continuous_slope : Continuous slope := by
  exact ((Real.continuous_mul_log.const_mul (-4)).sub (continuous_id.const_mul 2))

theorem hasDerivAt_value_zero : HasDerivAt value 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht : Tendsto (fun x : ℝ => -2*(x*Real.log x)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((Real.continuous_mul_log.const_mul (-2)).tendsto 0).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  exact Eventually.of_forall fun x => by
    simp only [slope_def_field,value_eq,sub_zero,Real.log_zero,mul_zero]
    by_cases hx : x=0
    · simp [hx]
    · field_simp

theorem hasDerivAt_value (x : ℝ) : HasDerivAt value (slope x) x := by
  by_cases hx : x=0
  · subst x
    simpa [slope] using hasDerivAt_value_zero
  · have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_mul_log hx)).const_mul (-2)
    have he : value = (fun y : ℝ => -2*(y*(y*Real.log y))) := by
      funext y
      rw [value_eq]
      ring
    rw [he]
    convert! hd using 1
    norm_num [slope]
    ring

def convexValue (x : ℝ) : ℝ := x^4+2*x^2+value x
def convexSlope (x : ℝ) : ℝ := 4*x^3+2*x-4*(x*Real.log x)

theorem continuous_convexSlope : Continuous convexSlope := by
  exact ((continuous_id.pow 3).const_mul 4 |>.add (continuous_id.const_mul 2)).sub
    (Real.continuous_mul_log.const_mul 4)

theorem hasDerivAt_convexValue (x : ℝ) : HasDerivAt convexValue (convexSlope x) x := by
  have hd := (((hasDerivAt_id x).pow 4).add (((hasDerivAt_id x).pow 2).const_mul 2)).add
    (hasDerivAt_value x)
  change HasDerivAt (fun y : ℝ => y^4+2*y^2+value y) (convexSlope x) x
  convert! hd using 1
  norm_num [convexSlope,slope]
  ring

theorem hasDerivAt_convexSlope {x : ℝ} (hx : x≠0) :
    HasDerivAt convexSlope (12*x^2-2-4*Real.log x) x := by
  have hd := (((hasDerivAt_id x).pow 3).const_mul 4 |>.add
    ((hasDerivAt_id x).const_mul 2)).sub ((Real.hasDerivAt_mul_log hx).const_mul 4)
  change HasDerivAt (fun y : ℝ => 4*y^3+2*y-4*(y*Real.log y)) _ x
  convert! hd using 1
  norm_num
  ring

theorem monotone_convexSlope : Monotone convexSlope := by
  have hpos : MonotoneOn convexSlope (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_convexSlope.continuousOn
    · intro x hx
      have hx' : 0<x := by simpa using hx
      exact (hasDerivAt_convexSlope hx'.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0<x := by simpa using hx
      rw [(hasDerivAt_convexSlope hx'.ne').deriv]
      have hl := Real.log_le_sub_one_of_pos hx'
      nlinarith [sq_nonneg (x-(1/6:ℝ))]
  have hodd (x : ℝ) : convexSlope (-x) = -convexSlope x := by
    simp only [convexSlope,Real.log_neg_eq_log]
    ring
  have hneg : MonotoneOn convexSlope (Iic 0) := by
    intro x hx y hy hxy
    have hy' : -y ∈ Ici (0 : ℝ) := by
      change 0 ≤ -y
      exact neg_nonneg.mpr hy
    have hx' : -x ∈ Ici (0 : ℝ) := by
      change 0 ≤ -x
      exact neg_nonneg.mpr hx
    have h := hpos hy' hx' (neg_le_neg hxy)
    simpa only [hodd,neg_le_neg_iff] using h
  intro x y hxy
  by_cases hx : 0≤x
  · exact hpos hx (hx.trans hxy) hxy
  by_cases hy : y≤0
  · exact hneg (hxy.trans hy) hy hxy
  have hx' : x ≤ 0 := le_of_not_ge hx
  have hy' : 0 ≤ y := le_of_not_ge hy
  have hzero_neg : (0 : ℝ) ∈ Iic 0 := by simp
  have hzero_pos : (0 : ℝ) ∈ Ici 0 := by simp
  exact (hneg hx' hzero_neg hx').trans (hpos hzero_pos hy' hy')

theorem convex_convexValue : ConvexOn ℝ univ convexValue := by
  apply Monotone.convexOn_univ_of_deriv (fun x => (hasDerivAt_convexValue x).differentiableAt)
  have he : deriv convexValue = convexSlope := funext fun x => (hasDerivAt_convexValue x).deriv
  rw [he]
  exact monotone_convexSlope

/-- Actual supporting slopes, including at the zero singular value. -/
theorem convexValue_tangent (x y : ℝ) :
    convexSlope x*(y-x) ≤ convexValue y-convexValue x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := convex_convexValue.le_slope_of_hasDerivAt (mem_univ x) (mem_univ y) hxy
      (hasDerivAt_convexValue x)
    rw [slope_def_field] at h
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp h
  · simp
  · have h := convex_convexValue.slope_le_of_hasDerivAt (mem_univ y) (mem_univ x) hyx
      (hasDerivAt_convexValue x)
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hyx)).mp h
    nlinarith


def correction (x : ℝ) : ℝ := x^4+2*x^2
def correctionSlope (x : ℝ) : ℝ := 4*x^3+4*x

theorem continuous_correctionSlope : Continuous correctionSlope := by
  unfold correctionSlope
  fun_prop

theorem correction_tangent (x y : ℝ) :
    correctionSlope x*(y-x) ≤ correction y-correction x := by
  have he : correction y-correction x-correctionSlope x*(y-x) =
      (y-x)^2*((y+x)^2+2*x^2+2) := by
    simp only [correction,correctionSlope]
    ring
  have hp : 0 ≤ (y-x)^2*((y+x)^2+2*x^2+2) := by positivity
  linarith

theorem value_eq_sub (x : ℝ) : value x = convexValue x-correction x := by
  simp only [convexValue,correction]
  ring

theorem slope_eq_sub (x : ℝ) : slope x = convexSlope x-correctionSlope x := by
  simp only [convexSlope,correctionSlope,slope]
  ring

theorem slope_eq_log_square (x : ℝ) : slope x = -2*(x*(Real.log (x^2)+1)) := by
  simp only [slope,Real.log_pow]
  ring

end
end EntropyFluctuation.EntropySquare

end -- Palomar public export section
