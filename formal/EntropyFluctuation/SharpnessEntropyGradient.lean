module

public import EntropyFluctuation.ConditionalVectorDefinitions
public import EntropyFluctuation.EigenvalueBounds
public import QICLean.Entropy.Relative.KleinInequality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

namespace EntropyFluctuation.EntropyGradient
open Matrix Finset Filter
open ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Faithfulness persists under a sufficiently small Hermitian linear
perturbation. The proof uses the actual least eigenvalue and operator norm. -/
theorem eventually_posDef_linear {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hX : X.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (ρ + t • X).PosDef := by
  have hc : Tendsto (fun t : ℝ => ‖t • X‖) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => t • X) 0 by fun_prop).tendsto.norm
  filter_upwards [hc.eventually_lt_const (Quantum.leastEigenvalue_pos hρ)] with t ht
  have hY : (t • X).IsHermitian :=
    hX.smul (isSelfAdjoint_iff.mpr (star_trivial t))
  have hb := add_le_add (Quantum.leastEigenvalue_algebraMap_le hρ)
    hY.isSelfAdjoint.neg_algebraMap_norm_le_self
  have hb' : algebraMap ℝ (Matrix n n ℂ) (Quantum.leastEigenvalue hρ - ‖t • X‖) ≤
      ρ + t • X := by
    simpa only [map_sub, sub_eq_add_neg, map_add, map_neg] using hb
  exact Matrix.isStrictlyPositive_iff_posDef.mp
    ((isStrictlyPositive_algebraMap (sub_pos.mpr ht)).of_le hb')

omit [DecidableEq n] [Nonempty n] in
theorem trace_linear {ρ X : Matrix n n ℂ}
    (hρ : ρ.trace = 1) (hX : X.trace = 0) (t : ℝ) :
    (ρ+t•X).trace = 1 := by
  simp only [Matrix.trace_add, Matrix.trace_smul, hρ, hX, smul_zero, add_zero]

omit [Nonempty n] in
/-- Two-sided Klein bounds give an actual entropy increment estimate. -/
theorem entropy_increment_bounds {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (hρtr : ρ.trace = 1) (hσtr : σ.trace = 1) :
    -((σ-ρ)*CFC.log σ).trace.re ≤ entropy σ - entropy ρ ∧
      entropy σ - entropy ρ ≤ -((σ-ρ)*CFC.log ρ).trace.re := by
  have h1 := quantumRelativeEntropy_nonneg hσ.posSemidef hσtr hρ.posSemidef hρtr
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hρ.isUnit)
  have h2 := quantumRelativeEntropy_nonneg hρ.posSemidef hρtr hσ.posSemidef hσtr
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hσ.isUnit)
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub] at h1 h2
  simp only [entropy, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  constructor <;> linarith

theorem log_linear_tendsto {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hX : X.IsHermitian) :
    Tendsto (fun t : ℝ => CFC.log (ρ+t•X)) (𝓝 0) (𝓝 (CFC.log ρ)) := by
  have hc : Tendsto (fun t : ℝ => ρ+t•X) (𝓝 0) (𝓝 ρ) := by
    simpa using (show ContinuousAt (fun t : ℝ => ρ+t•X) 0 by fun_prop).tendsto
  have hset : Tendsto (fun t : ℝ => ρ+t•X) (𝓝 0)
      (𝓝[{A : Matrix n n ℂ | IsSelfAdjoint A ∧ IsUnit A}] ρ) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨hc,(eventually_posDef_linear hρ hX).mono
      (fun _ hp => ⟨hp.isHermitian.isSelfAdjoint,hp.isUnit⟩)⟩
  exact (CFC.continuousOn_log ρ ⟨hρ.isHermitian.isSelfAdjoint,hρ.isUnit⟩).tendsto.comp hset

theorem log_pairing_tendsto_zero {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hX : X.IsHermitian) :
    Tendsto (fun t : ℝ => (X*(CFC.log ρ-CFC.log (ρ+t•X))).trace.re)
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun L : Matrix n n ℂ => (X*(CFC.log ρ-L)).trace.re) := by
    fun_prop
  simpa only [sub_self, mul_zero, Matrix.trace_zero, Complex.zero_re, Function.comp_def] using
    (hc.tendsto (CFC.log ρ)).comp (log_linear_tendsto hρ hX)

omit [Nonempty n] in
theorem entropy_linear_remainder_bound {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hρtr : ρ.trace = 1) (hXtr : X.trace = 0)
    (t : ℝ) (ht : (ρ+t•X).PosDef) :
    ‖entropy (ρ+t•X)-entropy ρ-t*(-(X*CFC.log ρ).trace.re)‖ ≤
      ‖t‖ * ‖(X*(CFC.log ρ-CFC.log (ρ+t•X))).trace.re‖ := by
  have hb := entropy_increment_bounds hρ ht hρtr (trace_linear hρtr hXtr t)
  simp only [add_sub_cancel_left, Matrix.smul_mul, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul] at hb
  let D := entropy (ρ+t•X)-entropy ρ-t*(-(X*CFC.log ρ).trace.re)
  let a := (X*(CFC.log ρ-CFC.log (ρ+t•X))).trace.re
  have hD : D ≤ 0 := by dsimp [D]; linarith [hb.2]
  have haD : t*a ≤ D := by
    dsimp [D,a]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    nlinarith [hb.1]
  change ‖D‖ ≤ ‖t‖*‖a‖
  rw [← norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos hD, abs_of_nonpos (haD.trans hD)]
  linarith

/-- Actual entropy differentiation on the faithful trace-one manifold.
No derivative of CFC.log is assumed: Klein's inequality and continuity of
the logarithm prove the first-order formula. -/
theorem entropy_hasDerivAt_linear {ρ X : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hρtr : ρ.trace = 1) (hX : X.IsHermitian) (hXtr : X.trace = 0) :
    HasDerivAt (fun t : ℝ => entropy (ρ+t•X)) (-(X*CFC.log ρ).trace.re) 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [zero_smul, add_zero, sub_zero, smul_eq_mul]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hnorm := (log_pairing_tendsto_zero hρ hX).norm
  rw [norm_zero] at hnorm
  have he := hnorm.eventually_lt_const hε
  filter_upwards [eventually_posDef_linear hρ hX,he] with t ht he
  exact (entropy_linear_remainder_bound hρ hρtr hXtr t ht).trans
    (by nlinarith [norm_nonneg t])

end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
