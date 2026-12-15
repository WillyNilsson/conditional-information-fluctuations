module

public import EntropyFluctuation.SharpnessAmplitudeConstraints
public import EntropyFluctuation.TripleGeometry

@[expose] public section

/-!
# The four actual subsystem factors in conditional information

This module identifies the entropy combination, its lifted gradient, and its
centered action with the actual conditional-information definitions. The final
unconditional SSA specialization is in `SharpnessConditionalSingular`.
-/

namespace EntropyFluctuation.ConditionalSaturation
open Matrix Finset ConditionalTraceMass EntropyGradient
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section

inductive Factor | ab | bc | b | whole
  deriving DecidableEq

instance : Fintype Factor where
  elems := {.ab,.bc,.b,.whole}
  complete := by intro i; cases i <;> simp

private theorem sum_factor {R : Type*} [AddCommMonoid R] (f : Factor → R) :
    ∑ i, f i = f .ab+f .bc+f .b+f .whole := by
  change (∑ i ∈ ({.ab,.bc,.b,.whole} : Finset Factor), f i) = _
  simp [add_assoc]

def leftType (dA dB dC : ℕ) : Factor → Type
  | .ab => Fin dA × Fin dB
  | .bc => Fin dB × Fin dC
  | .b => Fin dB
  | .whole => ABC dA dB dC

def rightType (dA _dB dC : ℕ) : Factor → Type
  | .ab => Fin dC
  | .bc => Fin dA
  | .b => Fin dA × Fin dC
  | .whole => Unit

instance leftFintype (dA dB dC : ℕ) (s : Factor) : Fintype (leftType dA dB dC s) := by
  cases s <;> dsimp [leftType] <;> infer_instance
instance rightFintype (dA dB dC : ℕ) (s : Factor) : Fintype (rightType dA dB dC s) := by
  cases s <;> dsimp [rightType] <;> infer_instance
instance leftDecidableEq (dA dB dC : ℕ) (s : Factor) : DecidableEq (leftType dA dB dC s) := by
  cases s <;> dsimp [leftType] <;> infer_instance
instance rightDecidableEq (dA dB dC : ℕ) (s : Factor) : DecidableEq (rightType dA dB dC s) := by
  cases s <;> dsimp [rightType] <;> infer_instance

def fullFactor (n : Type*) : n ≃ n × Unit where
  toFun i := (i,())
  invFun i := i.1
  left_inv _ := rfl
  right_inv := by intro ⟨i,u⟩; cases u; rfl

def factor (dA dB dC : ℕ) : (s : Factor) →
    ABC dA dB dC ≃ leftType dA dB dC s × rightType dA dB dC s
  | .ab => tripleAB (Fin dA) (Fin dB) (Fin dC)
  | .bc => tripleBC (Fin dA) (Fin dB) (Fin dC)
  | .b => tripleB (Fin dA) (Fin dB) (Fin dC)
  | .whole => fullFactor (ABC dA dB dC)

def coefficient : Factor → ℝ
  | .ab => 1
  | .bc => 1
  | .b => -1
  | .whole => -1

variable {dA dB dC : ℕ}

private theorem reduce_full (ρ : MatABC dA dB dC) :
    reduce (fullFactor (ABC dA dB dC)) ρ = ρ := by
  ext i j
  simp [reduce,fullFactor]

private theorem embed_full (M : MatABC dA dB dC) :
    embed (fullFactor (ABC dA dB dC)) M = M := by
  ext i j
  simp [embed,fullFactor,Matrix.kroneckerMap_apply]

private theorem embed_AB (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    embed (tripleAB (Fin dA) (Fin dB) (Fin dC)) M = liftAB M := rfl

/-- The actual four-marginal entropy combination is exactly conditional information. -/
theorem entropy_family (ρ : MatABC dA dB dC) :
    entropyCombination (factor dA dB dC) coefficient ρ = conditionalInformation ρ := by
  unfold entropyCombination
  rw [sum_factor]
  dsimp only [coefficient,factor,leftFintype,rightFintype,leftDecidableEq,rightDecidableEq,
    leftType,rightType]
  rw [fin_reduceAB,fin_reduceBC,fin_reduceB,reduce_full]
  simp only [one_mul,neg_one_mul]
  rw [conditionalInformation_eq_entropies]
  ring_nf
  rfl

/-- The actual gradient is precisely the conditional log-defect operator. -/
theorem gradient_family (ρ : MatABC dA dB dC) :
    entropyGradientOperator (factor dA dB dC) coefficient ρ = informationOperator ρ := by
  unfold entropyGradientOperator
  rw [sum_factor]
  dsimp only [coefficient,factor,leftFintype,rightFintype,leftDecidableEq,rightDecidableEq,
    leftType,rightType]
  simp only [modularOperator,fin_reduceAB,fin_reduceBC,fin_reduceB,
    reduce_full,embed_full,one_smul,neg_one_smul,neg_neg]
  change -embed (tripleAB (Fin dA) (Fin dB) (Fin dC)) (CFC.log (marginalAB ρ)) +
    -embed (tripleBC (Fin dA) (Fin dB) (Fin dC)) (CFC.log (marginalBC ρ)) +
    embed (tripleB (Fin dA) (Fin dB) (Fin dC)) (CFC.log (marginalB ρ)) + CFC.log ρ = _
  rw [embed_AB,fin_embedBC,fin_embedB]
  unfold informationOperator conditionalLog
  abel

theorem centered_family (ρ : MatABC dA dB dC) :
    (∑ s, coefficient s • (modularOperator (factor dA dB dC s) ρ -
      entropy (reduce (factor dA dB dC s) ρ) • (1 : MatABC dA dB dC))) =
      informationOperator ρ-conditionalInformation ρ • (1 : MatABC dA dB dC) := by
  simp only [smul_sub,smul_smul,sum_sub_distrib,← Finset.sum_smul]
  change entropyGradientOperator (factor dA dB dC) coefficient ρ -
    entropyCombination (factor dA dB dC) coefficient ρ • 1 = _
  rw [gradient_family,entropy_family]

/-- Algebraic specialization of the general active principle. The final
SSA theorem supplies the validity hypothesis from its actual imported proof. -/
theorem conditional_vector_exact_of_validity
    (hvalid : ∀ σ : MatABC dA dB dC, σ.PosSemidef → σ.trace = 1 →
      0 ≤ conditionalInformation σ)
    {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (hI : conditionalInformation ρ = 0) :
    vectorAB ρ+vectorBC ρ = vectorB ρ+vectorABC ρ := by
  have h := AmplitudeConstraints.active_entropy_constraint_posSemidef
    (factor dA dB dC) coefficient 0 ρ hρ htrace
    (fun σ hσ ht => by rw [entropy_family]; exact hvalid σ hσ ht)
    (by rw [entropy_family]; exact hI)
  rw [centered_family] at h
  have hz : vectorAB ρ+vectorBC ρ-vectorB ρ-vectorABC ρ = 0 := by
    rw [conditional_vector_defect,h,Quantum.hsVector_zero]
  exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)

end
end EntropyFluctuation.ConditionalSaturation

end -- Palomar public export section
