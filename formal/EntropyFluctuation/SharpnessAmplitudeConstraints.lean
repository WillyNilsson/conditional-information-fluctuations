module

public import EntropyFluctuation.SharpnessEntropyDilation
public import EntropyFluctuation.SharpnessActiveConstraints
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Active entropy constraints for arbitrary amplitudes

Rectangular amplitudes include both pure-state vectors (one column) and
square-root density matrices. No positive-definiteness assumption is imposed.
-/

namespace EntropyFluctuation.AmplitudeConstraints
open Matrix Finset Filter ConditionalTraceMass EntropyGradient
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section

section Reshape
variable {n p a b : Type*} [Fintype n] [Fintype p] [Fintype a] [Fintype b]
  [DecidableEq n] [DecidableEq p] [DecidableEq a] [DecidableEq b]

def reshape (e : n ≃ a × b) (M : Matrix n p ℂ) : Matrix a (b × p) ℂ :=
  fun i kj => M (e.symm (i,kj.1)) kj.2

def reshapeMap (e : n ≃ a × b) : Matrix n p ℂ →ₗ[ℝ] Matrix a (b × p) ℂ where
  toFun := reshape e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq p] [DecidableEq a] [DecidableEq b] in
/-- Reshaping an actual amplitude gives the actual partial trace. -/
theorem reshape_product (e : n ≃ a × b) (M N : Matrix n p ℂ) :
    reshape e M*(reshape e N).conjTranspose = reduce e (M*N.conjTranspose) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,reshape,reduce,Fintype.sum_prod_type]

end Reshape

section Family
variable {n p ι : Type*} [Fintype n] [Fintype p] [Fintype ι]
  [DecidableEq n] [DecidableEq p] [DecidableEq ι]
  {a b : ι → Type*} [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
  [∀ s, DecidableEq (a s)] [∀ s, DecidableEq (b s)]

omit [DecidableEq n] [DecidableEq ι] in
/-- Actual entropy differentiation of arbitrary reduced Gram matrices.
The zero trace direction removes the normalization term. -/
theorem entropyCombination_gram_hasDerivAt
    (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    (M : ℝ → Matrix n p ℂ) (N : Matrix n p ℂ) (x : ℝ)
    (hM : HasDerivAt M N x) (hcont : Continuous M)
    (htr : (N*(M x).conjTranspose+M x*N.conjTranspose).trace = 0) :
    HasDerivAt (fun t => entropyCombination e coeff (M t*(M t).conjTranspose))
      (((N*(M x).conjTranspose+M x*N.conjTranspose)*
        entropyGradientOperator e coeff (M x*(M x).conjTranspose)).trace.re) x := by
  rw [entropyGradientOperator_pairing]
  unfold entropyCombination
  apply HasDerivAt.fun_sum
  intro s _
  let L := (reshapeMap (p := p) (e s)).toContinuousLinearMap
  have hd : HasDerivAt (fun t => reshape (e s) (M t)) (reshape (e s) N) x :=
    L.hasFDerivAt.comp_hasDerivAt x hM
  have hc : Continuous (fun t => reshape (e s) (M t)) := L.continuous.comp hcont
  have he := EntropyDilation.entropy_gram_hasDerivAt_curve
    (fun t => reshape (e s) (M t)) (reshape (e s) N) x hd hc
  have he' : HasDerivAt (fun t => entropy (reduce (e s) (M t*(M t).conjTranspose)))
      (-(reduce (e s) (N*(M x).conjTranspose+M x*N.conjTranspose)*
        CFC.log (reduce (e s) (M x*(M x).conjTranspose))).trace.re) x := by
    convert! he using 1
    · funext t
      rw [reshape_product]
    · rw [reshape_product,reshape_product,reshape_product]
      have ha := (reduceMap (e s)).map_add (N*(M x).conjTranspose) (M x*N.conjTranspose)
      change reduce (e s) (N*(M x).conjTranspose+M x*N.conjTranspose) =
        reduce (e s) (N*(M x).conjTranspose)+reduce (e s) (M x*N.conjTranspose) at ha
      rw [← ha,Matrix.mul_add,mul_one,Matrix.trace_add,Complex.add_re,reduce_trace,htr,
        Complex.zero_re,add_zero]
  exact he'.const_mul (coeff s)

end Family

section NormalizedCurve
variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

def normalizer (v t : ℝ) : ℝ := (Real.sqrt (1+t^2*v))⁻¹

def normalizedCurve (M N : Matrix n p ℂ) (v t : ℝ) : Matrix n p ℂ :=
  normalizer v t • (M+t•N)

private theorem normalizer_base_pos (v t : ℝ) (hv : 0≤v) : 0<1+t^2*v := by
  positivity

theorem normalizer_continuous (v : ℝ) (hv : 0≤v) : Continuous (normalizer v) := by
  apply Continuous.inv₀
  · exact (show Continuous (fun t : ℝ => 1+t^2*v) by fun_prop).sqrt
  · intro t
    exact (Real.sqrt_pos.mpr (normalizer_base_pos v t hv)).ne'

theorem normalizer_hasDerivAt_zero (v : ℝ) : HasDerivAt (normalizer v) 0 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1+t^2*v) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const v).const_add 1
  have hs := hd.sqrt (by norm_num)
  have hi := hs.inv (by norm_num)
  convert! hi using 1
  simp

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem normalizedCurve_continuous (M N : Matrix n p ℂ) (v : ℝ) (hv : 0≤v) :
    Continuous (normalizedCurve M N v) := by
  exact (normalizer_continuous v hv).smul (by fun_prop)

omit [DecidableEq n] in
theorem normalizedCurve_hasDerivAt (M N : Matrix n p ℂ) (v : ℝ) :
    HasDerivAt (normalizedCurve M N v) N 0 := by
  have hd : HasDerivAt (fun t : ℝ => M+t•N) N 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  have hs := (normalizer_hasDerivAt_zero v).smul hd
  convert! hs using 1
  simp [normalizer]

omit [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p] in
theorem normalizedCurve_zero (M N : Matrix n p ℂ) (v : ℝ) :
    normalizedCurve M N v 0 = M := by
  simp [normalizedCurve,normalizer]


omit [DecidableEq n] [DecidableEq p] in
theorem gram_trace_re_nonneg (M : Matrix n p ℂ) : 0 ≤ (M*M.conjTranspose).trace.re :=
  (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose M).trace_nonneg).1

omit [DecidableEq p] in
private theorem gram_trace_im (M : Matrix n p ℂ) : (M*M.conjTranspose).trace.im = 0 := by
  simpa only [mul_one] using Quantum.trace_hermitian_pair_im
    (Matrix.isHermitian_mul_conjTranspose_self M) Matrix.isHermitian_one

omit [DecidableEq p] in
/-- The selected perturbation is exactly normalized for every real parameter. -/
theorem normalizedCurve_trace (M N : Matrix n p ℂ)
    (hM : (M*M.conjTranspose).trace = 1)
    (hX : (N*M.conjTranspose+M*N.conjTranspose).trace = 0) (t : ℝ) :
    let v := (N*N.conjTranspose).trace.re
    (normalizedCurve M N v t*(normalizedCurve M N v t).conjTranspose).trace = 1 := by
  let v := (N*N.conjTranspose).trace.re
  have hv : 0≤v := gram_trace_re_nonneg N
  have hx : (N*M.conjTranspose).trace.re+(M*N.conjTranspose).trace.re = 0 := by
    simpa only [Matrix.trace_add,Complex.add_re,Complex.zero_re] using congrArg Complex.re hX
  have hlin : ((M+t•N)*(M+t•N).conjTranspose).trace.re = 1+t^2*v := by
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_add,
      Matrix.trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,hM,Complex.one_re]
    dsimp [v]
    have ht := congrArg (fun z : ℝ => t*z) hx
    nlinarith
  have hq : 0<1+t^2*v := normalizer_base_pos v t hv
  have hs : (Real.sqrt (1+t^2*v))^2 = 1+t^2*v := Real.sq_sqrt hq.le
  have hsne : Real.sqrt (1+t^2*v) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  apply Complex.ext
  · change (normalizedCurve M N v t*(normalizedCurve M N v t).conjTranspose).trace.re = 1
    simp only [normalizedCurve,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,hlin,normalizer]
    field_simp
    nlinarith [hs]
  · exact gram_trace_im _

end NormalizedCurve

section Active
variable {n p ι : Type*} [Fintype n] [Fintype p] [Fintype ι]
  [DecidableEq n] [DecidableEq p] [DecidableEq ι]
  {a b : ι → Type*} [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
  [∀ s, DecidableEq (a s)] [∀ s, DecidableEq (b s)]

/-- The general active entropy-constraint principle, including singular
marginals and pure states. Validity is assumed only on the chosen rectangular
amplitude space; the entropy derivative and matrix action identity are proved. -/
theorem active_entropy_constraint_amplitude
    (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ) (c : ℝ)
    (M : Matrix n p ℂ) (hM : (M*M.conjTranspose).trace = 1)
    (hvalid : ∀ L : Matrix n p ℂ, (L*L.conjTranspose).trace = 1 →
      c ≤ entropyCombination e coeff (L*L.conjTranspose))
    (hsat : entropyCombination e coeff (M*M.conjTranspose) = c) :
    (∑ s, coeff s • (modularOperator (e s) (M*M.conjTranspose) -
      entropy (reduce (e s) (M*M.conjTranspose)) • (1 : Matrix n n ℂ))) * M = 0 := by
  let ρ := M*M.conjTranspose
  let G := entropyGradientOperator e coeff ρ
  let A := G-c•(1 : Matrix n n ℂ)
  let N := A*M
  let X := N*M.conjTranspose+M*N.conjTranspose
  let v := (N*N.conjTranspose).trace.re
  have hρ : ρ.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  have hρtr : ρ.trace = 1 := hM
  have hG : G.IsHermitian := entropyGradientOperator_hermitian e coeff ρ
  have hA : A.IsHermitian := hG.sub
    (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial c)))
  have hAstar : A.conjTranspose = A := hA
  have hmean : (ρ*G).trace.re = c := by
    change (ρ*entropyGradientOperator e coeff ρ).trace.re = c
    rw [entropyGradientOperator_pairing]
    exact hsat
  have hmeanA : (ρ*A).trace = 0 := by
    apply Complex.ext
    · dsimp [A]
      simp only [Matrix.mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,Matrix.trace_smul,
        Complex.sub_re,Complex.smul_re,smul_eq_mul,hmean,hρtr,Complex.one_re]
      ring
    · exact Quantum.trace_hermitian_pair_im hρ.isHermitian hA
  have hXe : X = A*ρ+ρ*A := by
    simp only [X,N,ρ,Matrix.conjTranspose_mul,hAstar,Matrix.mul_assoc]
  have hXtr : X.trace = 0 := by
    rw [hXe,Matrix.trace_add,Matrix.trace_mul_comm A ρ,hmeanA]
    simp
  have hv : 0≤v := gram_trace_re_nonneg N
  let L := normalizedCurve M N v
  have hL0 : L 0 = M := normalizedCurve_zero M N v
  have hd := entropyCombination_gram_hasDerivAt e coeff L N 0
    (normalizedCurve_hasDerivAt M N v) (normalizedCurve_continuous M N v hv)
    (by simpa only [hL0] using hXtr)
  have hm : IsLocalMin (fun t => entropyCombination e coeff (L t*(L t).conjTranspose)) 0 := by
    apply Eventually.of_forall
    intro t
    change entropyCombination e coeff (L 0*(L 0).conjTranspose) ≤
      entropyCombination e coeff (L t*(L t).conjTranspose)
    rw [hL0,hsat]
    exact hvalid (L t) (normalizedCurve_trace M N hM hXtr t)
  have hstat : (X*G).trace.re = 0 := by
    simpa only [hL0] using hm.hasDerivAt_eq_zero hd
  have hGexpand : G = A+c•(1 : Matrix n n ℂ) := by dsimp [A]; abel
  have hNstar : N.conjTranspose = M.conjTranspose*A := by
    simp only [N,Matrix.conjTranspose_mul,hAstar]
  have hfirst : ((N*M.conjTranspose)*A).trace = (N*N.conjTranspose).trace := by
    rw [Matrix.mul_assoc,hNstar]
  have hsecond : ((M*N.conjTranspose)*A).trace = (N*N.conjTranspose).trace := by
    rw [Matrix.trace_mul_cycle]
  have hpair : (X*G).trace.re = 2*v := by
    rw [hGexpand,Matrix.mul_add,Matrix.mul_smul,mul_one,Matrix.trace_add,Matrix.trace_smul,
      Complex.add_re,Complex.smul_re,hXtr,Complex.zero_re,smul_zero,add_zero]
    dsimp [X]
    rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re,hfirst,hsecond]
    dsimp [v]
    ring
  have hvzero : v=0 := by linarith
  have hNzero : N=0 := by
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    apply Complex.ext
    · exact hvzero
    · exact gram_trace_im N
  have he : (∑ s, coeff s • (modularOperator (e s) ρ -
      entropy (reduce (e s) ρ) • (1 : Matrix n n ℂ))) = A := by
    simp only [smul_sub,smul_smul,sum_sub_distrib,← Finset.sum_smul]
    change entropyGradientOperator e coeff ρ - entropyCombination e coeff ρ • 1 = A
    rw [hsat]
  rw [he]
  exact hNzero


/-- The mixed-state form, allowing singular global states and singular
marginals, expressed using the actual square-root-state action. -/
theorem active_entropy_constraint_posSemidef
    (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ) (c : ℝ)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hvalid : ∀ σ : Matrix n n ℂ, σ.PosSemidef → σ.trace = 1 →
      c ≤ entropyCombination e coeff σ)
    (hsat : entropyCombination e coeff ρ = c) :
    (∑ s, coeff s • (modularOperator (e s) ρ -
      entropy (reduce (e s) ρ) • (1 : Matrix n n ℂ))) * CFC.sqrt ρ = 0 := by
  have hsqrt : (CFC.sqrt ρ).conjTranspose = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hgram : CFC.sqrt ρ*(CFC.sqrt ρ).conjTranspose = ρ := by
    rw [hsqrt,CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
  have h := active_entropy_constraint_amplitude e coeff c (CFC.sqrt ρ)
    (by rw [hgram]; exact htrace)
    (fun L hL => hvalid _ (Matrix.posSemidef_self_mul_conjTranspose L) hL)
    (by rw [hgram]; exact hsat)
  simpa only [hgram] using h

end Active

section Pure
variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n] [DecidableEq ι]
  {a b : ι → Type*} [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
  [∀ s, DecidableEq (a s)] [∀ s, DecidableEq (b s)]

def pureAmplitude (ψ : n → ℂ) : Matrix n Unit ℂ := fun i _ => ψ i

def pureState (ψ : n → ℂ) : Matrix n n ℂ :=
  pureAmplitude ψ*(pureAmplitude ψ).conjTranspose

/-- The pure-state vector form of the active entropy-constraint principle.
Trace one of the actual rank-one Gram matrix is the normalization condition. -/
theorem active_entropy_constraint_pure
    (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ) (c : ℝ)
    (ψ : n → ℂ) (hψ : (pureState ψ).trace = 1)
    (hvalid : ∀ φ : n → ℂ, (pureState φ).trace = 1 →
      c ≤ entropyCombination e coeff (pureState φ))
    (hsat : entropyCombination e coeff (pureState ψ) = c) :
    (∑ s, coeff s • (modularOperator (e s) (pureState ψ) -
      entropy (reduce (e s) (pureState ψ)) • (1 : Matrix n n ℂ))) *ᵥ ψ = 0 := by
  have hv (L : Matrix n Unit ℂ) (hL : (L*L.conjTranspose).trace = 1) :
      c ≤ entropyCombination e coeff (L*L.conjTranspose) := by
    let φ : n → ℂ := fun i => L i ()
    have he : L = pureAmplitude φ := by ext i j; cases j; rfl
    rw [he]
    exact hvalid φ (by simpa only [he,pureState] using hL)
  have h := active_entropy_constraint_amplitude e coeff c (pureAmplitude ψ) hψ hv hsat
  funext i
  simpa only [pureState,Matrix.mul_apply,Matrix.mulVec,dotProduct,pureAmplitude,
    Matrix.zero_apply,Pi.zero_apply] using congrArg (fun K : Matrix n Unit ℂ => K i ()) h

end Pure
end
end EntropyFluctuation.AmplitudeConstraints

end -- Palomar public export section
