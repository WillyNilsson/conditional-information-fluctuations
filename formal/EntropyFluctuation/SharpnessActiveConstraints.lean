module

public import EntropyFluctuation.SharpnessEntropyGradient
public import EntropyFluctuation.SharpnessSubsystems
public import EntropyFluctuation.InformationGeometry

@[expose] public section

namespace EntropyFluctuation.EntropyGradient
open Matrix Finset Filter ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private theorem hermitian_trace_im {G : Matrix n n ℂ} (hG : G.IsHermitian) : G.trace.im = 0 := by
  simpa only [mul_one] using Quantum.trace_hermitian_pair_im hG Matrix.isHermitian_one

omit [Nonempty n] in
/-- A Hermitian observable stationary against every physical trace-zero
direction annihilates its centered square-root-state vector. -/
theorem stationary_observable_action_zero {ρ G : Matrix n n ℂ} (c : ℝ)
    (hρ : ρ.PosDef) (hρtr : ρ.trace = 1) (hG : G.IsHermitian)
    (hmean : (ρ*G).trace.re = c)
    (hstationary : ∀ X : Matrix n n ℂ, X.IsHermitian → X.trace = 0 → (X*G).trace.re = 0) :
    (G-c•(1 : Matrix n n ℂ))*CFC.sqrt ρ = 0 := by
  let X := G*ρ+ρ*G-(2*c)•ρ
  have hX : X.IsHermitian := by
    change star X = X
    dsimp [X]
    rw [star_sub,star_add,star_mul,star_mul,star_smul,
      hG.isSelfAdjoint.star_eq,hρ.isHermitian.isSelfAdjoint.star_eq,star_trivial]
    abel
  have hXtr : X.trace = 0 := by
    apply Complex.ext
    · dsimp [X]
      simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,
        Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,
        hρtr,Complex.one_re]
      rw [Matrix.trace_mul_comm G ρ,hmean]
      ring
    · exact hermitian_trace_im hX
  have hc : ((G*ρ)*G).trace = (ρ*G^2).trace := by
    rw [Matrix.trace_mul_cycle,pow_two]
    exact Matrix.trace_mul_comm (G*G) ρ
  have hp : ((ρ*G)*G).trace = (ρ*G^2).trace := by rw [pow_two,mul_assoc]
  have hq : (ρ*G^2).trace.re = c^2 := by
    have hs := hstationary X hX hXtr
    dsimp [X] at hs
    simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,
      Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Complex.sub_re,
      Complex.add_re,Complex.smul_re,smul_eq_mul,hc,hp,hmean] at hs
    nlinarith
  let A := G-c•(1 : Matrix n n ℂ)
  have hA : A.IsHermitian := hG.sub
    (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr (star_trivial c)))
  have hv : (ρ*A^2).trace.re = 0 := by
    have hq' : (ρ*(G*G)).trace.re = c^2 := by simpa only [pow_two] using hq
    dsimp [A]
    simp only [pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.smul_mul,mul_one,one_mul,Matrix.trace_sub,
      Matrix.trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,
      hq',hmean,hρtr,Complex.one_re]
    ring
  have hn : ‖Quantum.hsVector (A*CFC.sqrt ρ)‖^2 = 0 :=
    (Quantum.action_norm_sq hρ.posSemidef hA).trans hv
  exact (Quantum.hsVector_eq_zero_iff _).mp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

section Single
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def modularOperator (e : n ≃ a × b) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  -embed e (CFC.log (reduce e ρ))

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem modularOperator_hermitian (e : n ≃ a × b) (ρ : Matrix n n ℂ) :
    (modularOperator e ρ).IsHermitian :=
  (embed_hermitian e (show (CFC.log (reduce e ρ)).IsHermitian from IsSelfAdjoint.log.isHermitian)).neg

end Single

section Family
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {a b : ι → Type*} [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
  [∀ s, DecidableEq (a s)] [∀ s, DecidableEq (b s)]
  [∀ s, Nonempty (a s)] [∀ s, Nonempty (b s)]

def entropyCombination (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    (ρ : Matrix n n ℂ) : ℝ := ∑ s, coeff s * entropy (reduce (e s) ρ)

def entropyGradientOperator (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ s, coeff s • modularOperator (e s) ρ

omit [Fintype n] [DecidableEq n] [Nonempty n] [∀ s, Nonempty (a s)] [∀ s, Nonempty (b s)] in
theorem entropyGradientOperator_hermitian (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    (ρ : Matrix n n ℂ) : (entropyGradientOperator e coeff ρ).IsHermitian := by
  have h (u : Finset ι) : (∑ s ∈ u, coeff s • modularOperator (e s) ρ).IsHermitian := by
    induction u using Finset.induction_on with
    | empty => simpa only [sum_empty] using (Matrix.isHermitian_zero : (0 : Matrix n n ℂ).IsHermitian)
    | @insert s u hs ih =>
      rw [sum_insert hs]
      exact ((modularOperator_hermitian (e s) ρ).smul
        (isSelfAdjoint_iff.mpr (star_trivial (coeff s)))).add ih
  exact h univ

omit [DecidableEq n] [Nonempty n] [DecidableEq ι] [∀ s, Nonempty (a s)] [∀ s, Nonempty (b s)] in
theorem entropyGradientOperator_pairing (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    (ρ X : Matrix n n ℂ) :
    (X*entropyGradientOperator e coeff ρ).trace.re =
      ∑ s, coeff s * (-(reduce (e s) X * CFC.log (reduce (e s) ρ)).trace.re) := by
  simp only [entropyGradientOperator,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum,
    Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,
    modularOperator,Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re,trace_embed_reduce]

omit [DecidableEq n] [Nonempty n] [DecidableEq ι] in
theorem entropyCombination_hasDerivAt (e : ∀ s, n ≃ a s × b s) (coeff : ι → ℝ)
    {ρ X : Matrix n n ℂ} (hρ : ρ.PosDef) (hρtr : ρ.trace = 1)
    (hX : X.IsHermitian) (hXtr : X.trace = 0) :
    HasDerivAt (fun t : ℝ => entropyCombination e coeff (ρ+t•X))
      ((X*entropyGradientOperator e coeff ρ).trace.re) 0 := by
  rw [entropyGradientOperator_pairing]
  simp only [entropyCombination,reduce_linear]
  apply HasDerivAt.fun_sum
  intro s _
  exact (entropy_hasDerivAt_linear (reduce_posDef (e s) hρ)
    (by rw [reduce_trace,hρtr]) (reduce_hermitian (e s) hX)
    (by rw [reduce_trace,hXtr])).const_mul (coeff s)

/-- General active entropy constraints at a faithful state. The reductions
and lifted logarithms are actual partial traces and tensor embeddings;
the entropy derivatives are proved from Klein's inequality above. -/
theorem active_entropy_constraint_faithful (e : ∀ s, n ≃ a s × b s)
    (coeff : ι → ℝ) (c : ℝ) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosDef) (hρtr : ρ.trace = 1)
    (hvalid : ∀ σ : Matrix n n ℂ, σ.PosDef → σ.trace = 1 →
      c ≤ entropyCombination e coeff σ)
    (hsat : entropyCombination e coeff ρ = c) :
    (∑ s, coeff s • (modularOperator (e s) ρ -
      entropy (reduce (e s) ρ) • (1 : Matrix n n ℂ))) * CFC.sqrt ρ = 0 := by
  let G := entropyGradientOperator e coeff ρ
  have hmean : (ρ*G).trace.re = c := by
    change (ρ*entropyGradientOperator e coeff ρ).trace.re = c
    rw [entropyGradientOperator_pairing]
    exact hsat
  have hstat (X : Matrix n n ℂ) (hX : X.IsHermitian) (hXtr : X.trace = 0) :
      (X*G).trace.re = 0 := by
    have hd := entropyCombination_hasDerivAt e coeff hρ hρtr hX hXtr
    have hm : IsLocalMin (fun t : ℝ => entropyCombination e coeff (ρ+t•X)) 0 := by
      change ∀ᶠ t : ℝ in 𝓝 0,
        entropyCombination e coeff (ρ+0•X) ≤ entropyCombination e coeff (ρ+t•X)
      simp only [zero_smul,add_zero,hsat]
      filter_upwards [eventually_posDef_linear hρ hX] with t ht
      exact hvalid (ρ+t•X) ht (trace_linear hρtr hXtr t)
    exact hm.hasDerivAt_eq_zero hd
  have hz := stationary_observable_action_zero c hρ hρtr
    (entropyGradientOperator_hermitian e coeff ρ) hmean hstat
  have he : (∑ s, coeff s • (modularOperator (e s) ρ -
      entropy (reduce (e s) ρ) • (1 : Matrix n n ℂ))) = G-c•(1 : Matrix n n ℂ) := by
    simp only [smul_sub,smul_smul,sum_sub_distrib,← Finset.sum_smul]
    change entropyGradientOperator e coeff ρ - entropyCombination e coeff ρ • 1 = _
    rw [hsat]
  rw [he]
  exact hz

end Family
end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
