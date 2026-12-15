module

public import EntropyFluctuation.MatrixSpectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Differentiating traces of scalar convex functions

The tangent inequality is proved by the actual two-eigenbasis trace formula.
Consequently no differentiability of the matrix functional calculus is assumed.
This includes functions whose scalar derivative is continuous at zero.
-/

namespace EntropyFluctuation.TraceGradient
open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_mul_finite (A : Matrix n n ℂ) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) A = cfc f A * cfc g A := by
  exact cfc_mul f g A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)

/-- The trace tangent inequality for any scalar function with a supporting
slope at every real point, on actual finite Hermitian matrices. -/
theorem trace_tangent {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f d : ℝ → ℝ) (htangent : ∀ x y, d x * (y-x) ≤ f y-f x) :
    ((B-A)*cfc d A).trace.re ≤ (cfc f B).trace.re-(cfc f A).trace.re := by
  have h1 := Quantum.trace_cfc_product hA hB (fun _ => 1) f
  have h2 := Quantum.trace_cfc_product hA hB f (fun _ => 1)
  have h3 := Quantum.trace_cfc_product hA hB d (fun x => x)
  have h4 := Quantum.trace_cfc_product hA hB (fun x => d x*x) (fun _ => 1)
  rw [cfc_const_one ℝ A hA.isSelfAdjoint,one_mul] at h1
  rw [cfc_const_one ℝ B hB.isSelfAdjoint,mul_one] at h2
  have hidA : cfc (fun x : ℝ => x) A = A := cfc_id ℝ A hA.isSelfAdjoint
  have hidB : cfc (fun x : ℝ => x) B = B := cfc_id ℝ B hB.isSelfAdjoint
  rw [hidB,Matrix.trace_mul_comm] at h3
  rw [cfc_mul_finite A,hidA,
    cfc_const_one ℝ B hB.isSelfAdjoint,mul_one,Matrix.trace_mul_comm] at h4
  rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,h1,h2,h3,h4,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  simpa only [one_mul,mul_one,sub_mul,mul_sub] using
    mul_le_mul_of_nonneg_right (htangent (hA.eigenvalues i) (hB.eigenvalues j))
      (Quantum.overlap_nonneg hA hB i j)

/-- The two supporting-plane inequalities bound the trace remainder by
an actual gradient increment pairing. -/
theorem trace_remainder_bound {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f d : ℝ → ℝ) (htangent : ∀ x y, d x*(y-x) ≤ f y-f x) :
    ‖(cfc f B).trace.re-(cfc f A).trace.re-((B-A)*cfc d A).trace.re‖ ≤
      ‖((B-A)*(cfc d B-cfc d A)).trace.re‖ := by
  have h1 := trace_tangent hA hB f d htangent
  have h2 := trace_tangent hB hA f d htangent
  have he : ((A-B)*cfc d B).trace.re = -((B-A)*cfc d B).trace.re := by
    rw [← neg_sub B A,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re]
  rw [he] at h2
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤
    (cfc f B).trace.re-(cfc f A).trace.re-((B-A)*cfc d A).trace.re)]
  exact (by linarith :
    (cfc f B).trace.re-(cfc f A).trace.re-((B-A)*cfc d A).trace.re ≤
      ((B-A)*cfc d B).trace.re-((B-A)*cfc d A).trace.re).trans (le_abs_self _)

/-- A continuous real scalar function acts continuously on any continuous
curve of Hermitian matrices, with no invertibility requirement. -/
theorem continuous_cfc_curve (d : ℝ → ℝ) (hd : Continuous d)
    (A : ℝ → Matrix n n ℂ) (hA : Continuous A) (hherm : ∀ t, (A t).IsHermitian) :
    Continuous (fun t => cfc d (A t)) := by
  exact hA.cfc_of_mem_nhdsSet d (s := Set.univ) (by simp)
    (fun t => (hherm t).isSelfAdjoint) hd.continuousOn

/-- A scalar trace function with continuous supporting slope is differentiable
along every differentiable Hermitian curve. The scalar tangent inequality
and continuity of its matrix functional calculus prove the derivative. -/
theorem trace_hasDerivAt_curve (f d : ℝ → ℝ) (hd : Continuous d)
    (htangent : ∀ x y, d x*(y-x) ≤ f y-f x)
    (A : ℝ → Matrix n n ℂ) (x : ℝ) (X : Matrix n n ℂ)
    (hA : HasDerivAt A X x) (hcont : Continuous A)
    (hherm : ∀ t, (A t).IsHermitian) :
    HasDerivAt (fun t => (cfc f (A t)).trace.re) (X*cfc d (A x)).trace.re x := by
  have hs := hA.tendsto_slope
  have hc := (continuous_cfc_curve d hd A hcont hherm).tendsto x
  have hz : Tendsto (fun t => ((slope A x t)*(cfc d (A t)-cfc d (A x))).trace.re)
      (𝓝[≠] x) (𝓝 0) := by
    have ht := hs.mul ((hc.mono_left nhdsWithin_le_nhds).sub (tendsto_const_nhds (x := cfc d (A x))))
    have hp : Continuous (fun M : Matrix n n ℂ => M.trace.re) := by fun_prop
    simpa only [sub_self,mul_zero,Matrix.trace_zero,Complex.zero_re,Function.comp_def]
      using (hp.tendsto _).comp ht
  have hm : Tendsto (fun t => ((slope A x t)*cfc d (A x)).trace.re)
      (𝓝[≠] x) (𝓝 (X*cfc d (A x)).trace.re) := by
    have hp : Continuous (fun M : Matrix n n ℂ => (M*cfc d (A x)).trace.re) := by fun_prop
    exact (hp.tendsto X).comp hs
  have herror : Tendsto (fun t => slope (fun u => (cfc f (A u)).trace.re) x t -
      ((slope A x t)*cfc d (A x)).trace.re) (𝓝[≠] x) (𝓝 0) := by
    have hznorm := hz.norm
    rw [norm_zero] at hznorm
    apply squeeze_zero_norm' _ hznorm
    apply Eventually.of_forall
    intro t
    have hb := trace_remainder_bound (hherm x) (hherm t) f d htangent
    have hb' := mul_le_mul_of_nonneg_left hb (norm_nonneg ((t-x)⁻¹))
    rw [← norm_mul,← norm_mul] at hb'
    simpa only [slope_def_module,Matrix.smul_mul,Matrix.trace_smul,
      Complex.smul_re,smul_eq_mul,mul_sub,Matrix.trace_sub,Complex.sub_re] using hb'
  rw [hasDerivAt_iff_tendsto_slope]
  simpa only [sub_add_cancel,zero_add] using herror.add hm

end
end EntropyFluctuation.TraceGradient

end -- Palomar public export section
