module

public import EntropyFluctuation.SharpnessTraceGradient
public import EntropyFluctuation.SharpnessEntropySquare
public import EntropyFluctuation.ConditionalVectorDefinitions
public import QICLean.Analysis.FunctionalCalculus.CfcConjugation
public import Mathlib.Analysis.Calculus.FDeriv.Linear

@[expose] public section

/-!
# Actual entropy differentiation through Hermitian dilation

Zero singular values are allowed. The scalar C¹ calculation is transferred
through the actual matrix functional calculus and actual Gram matrices.
-/

namespace EntropyFluctuation.EntropyDilation
open Matrix Finset Filter ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section

section FunctionalCalculus
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cfc_mul_finite (A : Matrix n n ℂ) (f g : ℝ → ℝ) :
    cfc (fun x => f x*g x) A = cfc f A*cfc g A :=
  cfc_mul f g A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)

private theorem cfc_log_square {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ => Real.log (x^2)) A = CFC.log (A^2) := by
  rw [cfc_comp' Real.log (fun x : ℝ => x^2) A
    ((A.finite_real_spectrum.image (fun x : ℝ => x^2)).continuousOn _)
    (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint,
    cfc_pow_id A 2 hA.isSelfAdjoint]
  rfl

theorem cfc_value {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc EntropySquare.value A = -(A^2*CFC.log (A^2)) := by
  have he : EntropySquare.value = (fun x : ℝ => -(x^2*Real.log (x^2))) := by
    funext x
    simp only [EntropySquare.value]
    ring
  rw [he,cfc_neg,cfc_mul_finite,cfc_pow_id A 2 hA.isSelfAdjoint,cfc_log_square hA]

theorem cfc_slope {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    cfc EntropySquare.slope A = (-2 : ℝ) • (A*(CFC.log (A^2)+1)) := by
  have he : EntropySquare.slope = (fun x : ℝ => -2*(x*(Real.log (x^2)+1))) :=
    funext EntropySquare.slope_eq_log_square
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id ℝ A hA.isSelfAdjoint
  rw [he,cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _),cfc_mul_finite,hid,
    cfc_add A _ _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_log_square hA,cfc_const_one ℝ A hA.isSelfAdjoint]

/-- The actual entropy-square trace derivative on arbitrary Hermitian curves. -/
theorem trace_value_hasDerivAt_curve (A : ℝ → Matrix n n ℂ) (x : ℝ) (X : Matrix n n ℂ)
    (hA : HasDerivAt A X x) (hcont : Continuous A) (hherm : ∀ t, (A t).IsHermitian) :
    HasDerivAt (fun t => (cfc EntropySquare.value (A t)).trace.re)
      (X*cfc EntropySquare.slope (A x)).trace.re x := by
  have h1 := TraceGradient.trace_hasDerivAt_curve EntropySquare.convexValue
    EntropySquare.convexSlope EntropySquare.continuous_convexSlope
    EntropySquare.convexValue_tangent A x X hA hcont hherm
  have h2 := TraceGradient.trace_hasDerivAt_curve EntropySquare.correction
    EntropySquare.correctionSlope EntropySquare.continuous_correctionSlope
    EntropySquare.correction_tangent A x X hA hcont hherm
  convert! h1.sub h2 using 1
  · funext t
    rw [show EntropySquare.value = (fun y => EntropySquare.convexValue y-EntropySquare.correction y)
      from funext EntropySquare.value_eq_sub,
      cfc_sub _ _ _ ((A t).finite_real_spectrum.continuousOn _)
        ((A t).finite_real_spectrum.continuousOn _),Matrix.trace_sub,Complex.sub_re]
    rfl
  · rw [show EntropySquare.slope = (fun y => EntropySquare.convexSlope y-EntropySquare.correctionSlope y)
      from funext EntropySquare.slope_eq_sub,
      cfc_sub _ _ _ ((A x).finite_real_spectrum.continuousOn _)
        ((A x).finite_real_spectrum.continuousOn _),Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]

end FunctionalCalculus

section Dilation
variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def dilation (M : Matrix a b ℂ) : Matrix (a ⊕ b) (a ⊕ b) ℂ :=
  Matrix.fromBlocks 0 M M.conjTranspose 0

def dilationMap : Matrix a b ℂ →ₗ[ℝ] Matrix (a ⊕ b) (a ⊕ b) ℂ where
  toFun := dilation
  map_add' M N := by
    simp only [dilation,Matrix.conjTranspose_add]
    simpa only [zero_add] using (Matrix.fromBlocks_add
      (0 : Matrix a a ℂ) M M.conjTranspose (0 : Matrix b b ℂ) 0 N N.conjTranspose 0).symm
  map_smul' t M := by
    simp only [dilation,Matrix.conjTranspose_smul,star_trivial,RingHom.id_apply]
    simpa only [smul_zero] using (Matrix.fromBlocks_smul t
      (0 : Matrix a a ℂ) M M.conjTranspose (0 : Matrix b b ℂ)).symm

omit [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] in
theorem dilation_hermitian (M : Matrix a b ℂ) : (dilation M).IsHermitian := by
  change (dilation M).conjTranspose = dilation M
  simp only [dilation,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,
    Matrix.conjTranspose_conjTranspose]

theorem dilation_square (M : Matrix a b ℂ) :
    dilation M^2 = Matrix.fromBlocks (M*M.conjTranspose) 0 0 (M.conjTranspose*M) := by
  simp only [pow_two,dilation,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]

omit [DecidableEq a] [DecidableEq b] in
private theorem trace_blocks (P : Matrix a a ℂ) (Q : Matrix b b ℂ) :
    (Matrix.fromBlocks P 0 0 Q).trace = P.trace+Q.trace := by
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]

/-- Gram matrices on opposite sides have the same actual entropy, including
zero eigenvalues. The proof uses the actual CFC intertwining identity. -/
theorem entropy_gram_swap (M : Matrix a b ℂ) :
    entropy (M*M.conjTranspose) = entropy (M.conjTranspose*M) := by
  have hi := ConditionalMovement.QuantumSSA.cfc_intertwine
    (Matrix.isHermitian_mul_conjTranspose_self M)
    (Matrix.isHermitian_conjTranspose_mul_self M) M
    (by simp only [Matrix.mul_assoc]) Real.log
  change CFC.log (M*M.conjTranspose)*M = M*CFC.log (M.conjTranspose*M) at hi
  have ht : ((M*M.conjTranspose)*CFC.log (M*M.conjTranspose)).trace =
      ((M.conjTranspose*M)*CFC.log (M.conjTranspose*M)).trace := by
    calc
      _ = (M.conjTranspose*(CFC.log (M*M.conjTranspose)*M)).trace := by
        rw [Matrix.trace_mul_cycle]
        exact Matrix.trace_mul_comm _ _
      _ = (M.conjTranspose*(M*CFC.log (M.conjTranspose*M))).trace := by rw [hi]
      _ = _ := by rw [Matrix.mul_assoc]
  simp only [entropy,ht]

theorem trace_value_dilation (M : Matrix a b ℂ) :
    (cfc EntropySquare.value (dilation M)).trace.re = 2*entropy (M*M.conjTranspose) := by
  rw [cfc_value (dilation_hermitian M),dilation_square,CFC.log,
    Matrix.cfc_fromBlocks_diag (Matrix.isHermitian_mul_conjTranspose_self M)
      (Matrix.isHermitian_conjTranspose_mul_self M) Real.log,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.trace_neg,Complex.neg_re,
    trace_blocks,Complex.add_re]
  change -((M*M.conjTranspose*CFC.log (M*M.conjTranspose)).trace.re+
    (M.conjTranspose*M*CFC.log (M.conjTranspose*M)).trace.re) = _
  have he := entropy_gram_swap M
  simp only [entropy] at he ⊢
  linarith

/-- The dilation trace gradient equals the derivative expressed through
actual reduced density matrices and their support-defined logarithms. -/
theorem dilation_gradient (M N : Matrix a b ℂ) :
    (dilation N*cfc EntropySquare.slope (dilation M)).trace.re =
      -2*((N*M.conjTranspose+M*N.conjTranspose)*
        (CFC.log (M*M.conjTranspose)+1)).trace.re := by
  have hi := ConditionalMovement.QuantumSSA.cfc_intertwine
    (Matrix.isHermitian_mul_conjTranspose_self M)
    (Matrix.isHermitian_conjTranspose_mul_self M) M
    (by simp only [Matrix.mul_assoc]) Real.log
  change CFC.log (M*M.conjTranspose)*M = M*CFC.log (M.conjTranspose*M) at hi
  have hs : (CFC.log (M*M.conjTranspose)+1)*M =
      M*(CFC.log (M.conjTranspose*M)+1) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,hi]
  have ht : ((N.conjTranspose*M)*(CFC.log (M.conjTranspose*M)+1)).trace =
      ((M*N.conjTranspose)*(CFC.log (M*M.conjTranspose)+1)).trace := by
    calc
      _ = (N.conjTranspose*((CFC.log (M*M.conjTranspose)+1)*M)).trace := by
        rw [Matrix.mul_assoc,← hs]
      _ = (((CFC.log (M*M.conjTranspose)+1)*M)*N.conjTranspose).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((CFC.log (M*M.conjTranspose)+1)*(M*N.conjTranspose)).trace := by
        rw [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm _ _
  rw [cfc_slope (dilation_hermitian M),dilation_square,CFC.log,
    Matrix.cfc_fromBlocks_diag (Matrix.isHermitian_mul_conjTranspose_self M)
      (Matrix.isHermitian_conjTranspose_mul_self M) Real.log]
  rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add]
  simp only [add_zero,zero_add,dilation,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul,trace_blocks,
    Complex.add_re,Matrix.add_mul,Matrix.trace_add,← Matrix.mul_assoc]
  simp only [CFC.log] at ht ⊢
  rw [ht]

/-- Entropy differentiation for arbitrary rectangular matrix amplitudes,
with no rank or invertibility assumption. -/
theorem entropy_gram_hasDerivAt_curve (M : ℝ → Matrix a b ℂ) (N : Matrix a b ℂ) (x : ℝ)
    (hM : HasDerivAt M N x) (hcont : Continuous M) :
    HasDerivAt (fun t => entropy (M t*(M t).conjTranspose))
      (-((N*(M x).conjTranspose+M x*N.conjTranspose)*
        (CFC.log (M x*(M x).conjTranspose)+1)).trace.re) x := by
  let L := (dilationMap (a := a) (b := b)).toContinuousLinearMap
  have hd : HasDerivAt (fun t => dilation (M t)) (dilation N) x :=
    L.hasFDerivAt.comp_hasDerivAt x hM
  have hc : Continuous (fun t => dilation (M t)) := L.continuous.comp hcont
  have hg := trace_value_hasDerivAt_curve (fun t => dilation (M t)) x (dilation N)
    hd hc (fun t => dilation_hermitian (M t))
  have hs := hg.const_mul (1/2 : ℝ)
  rw [dilation_gradient] at hs
  convert! hs using 1
  · funext t
    rw [trace_value_dilation]
    ring
  · ring

end Dilation
end
end EntropyFluctuation.EntropyDilation

end -- Palomar public export section
