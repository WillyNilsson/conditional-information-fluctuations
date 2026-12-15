module

public import EntropyFluctuation.TensorVectorTransport
public import EntropyFluctuation.MarginalGeometry

@[expose] public section

/-! Concrete tripartite information geometry on arbitrary finite basis types,
transported exactly to the Fin-indexed quantum theorem. -/
namespace EntropyFluctuation.EntropyGradient
open Matrix Finset ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section

def tripleAB (A B C : Type*) : (A × B × C) ≃ (A × B) × C :=
  (Equiv.prodAssoc A B C).symm
def tripleBC (A B C : Type*) : (A × B × C) ≃ (B × C) × A :=
  Equiv.prodComm A (B × C)
def tripleB (A B C : Type*) : (A × B × C) ≃ B × A × C :=
  TensorIndex.swapFirstTwo A B C

def subsystemEntropy {n a b : Type*} [Fintype n] [Fintype a] [Fintype b]
    [DecidableEq n] [DecidableEq a] [DecidableEq b]
    (e : n ≃ a × b) (ρ : Matrix n n ℂ) : ℝ :=
  -(reduce e ρ * CFC.log (reduce e ρ)).trace.re

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def tripleDeficit (ρ : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  subsystemEntropy (tripleAB A B C) ρ + subsystemEntropy (tripleBC A B C) ρ -
    subsystemEntropy (tripleB A B C) ρ - entropy ρ

def tripleVectorDefect (ρ : Matrix (A × B × C) (A × B × C) ℂ) :
    EuclideanSpace ℂ ((A × B × C) × (A × B × C)) :=
  subsystemInformationVector (tripleAB A B C) ρ +
    subsystemInformationVector (tripleBC A B C) ρ -
    subsystemInformationVector (tripleB A B C) ρ - Quantum.selfInformationVector ρ

def finToTriple : ABC (Fintype.card A) (Fintype.card B) (Fintype.card C) ≃ A × B × C :=
  (Fintype.equivFin A).symm.prodCongr
    ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)

section Fin
variable {dA dB dC : ℕ}

theorem fin_reduceAB (ρ : MatABC dA dB dC) :
    reduce (tripleAB (Fin dA) (Fin dB) (Fin dC)) ρ = marginalAB ρ := rfl
theorem fin_reduceBC (ρ : MatABC dA dB dC) :
    reduce (tripleBC (Fin dA) (Fin dB) (Fin dC)) ρ = marginalBC ρ := rfl
theorem fin_reduceB (ρ : MatABC dA dB dC) :
    reduce (tripleB (Fin dA) (Fin dB) (Fin dC)) ρ = marginalB ρ := by
  ext i j
  simp [reduce, tripleB, TensorIndex.swapFirstTwo, marginalB, Fintype.sum_prod_type]

theorem fin_embedBC (M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) :
    embed (tripleBC (Fin dA) (Fin dB) (Fin dC)) M = liftBC M := by
  ext i j
  change M i.2 j.2 * (1 : Matrix (Fin dA) (Fin dA) ℂ) i.1 j.1 =
    (1 : Matrix (Fin dA) (Fin dA) ℂ) i.1 j.1 * M i.2 j.2
  exact mul_comm _ _

theorem fin_embedB (M : Matrix (Fin dB) (Fin dB) ℂ) :
    embed (tripleB (Fin dA) (Fin dB) (Fin dC)) M = liftB M := by
  ext i j
  simp only [embed, tripleB, TensorIndex.swapFirstTwo, Equiv.coe_fn_mk,
    Matrix.submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  unfold liftB
  simp only [kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem fin_vectorAB (ρ : MatABC dA dB dC) :
    subsystemInformationVector (tripleAB (Fin dA) (Fin dB) (Fin dC)) ρ = vectorAB ρ := by
  rw [vectorAB_as_lift]
  rfl

theorem fin_vectorBC (ρ : MatABC dA dB dC) :
    subsystemInformationVector (tripleBC (Fin dA) (Fin dB) (Fin dC)) ρ = vectorBC ρ := by
  unfold subsystemInformationVector Quantum.centeredSelfInformation
  rw [fin_reduceBC, embed_sub, embed_neg, embed_real_scalar, fin_embedBC]
  rfl

theorem fin_vectorB (ρ : MatABC dA dB dC) :
    subsystemInformationVector (tripleB (Fin dA) (Fin dB) (Fin dC)) ρ = vectorB ρ := by
  unfold subsystemInformationVector Quantum.centeredSelfInformation
  rw [fin_reduceB, embed_sub, embed_neg, embed_real_scalar, fin_embedB]
  rfl

end Fin

theorem fin_triple_entropy {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : ρ.IsHermitian) :
    conditionalInformation (ρ.submatrix (finToTriple (A := A) (B := B) (C := C))
      finToTriple) = tripleDeficit ρ := by
  let u := finToTriple (A := A) (B := B) (C := C)
  have hAB := subsystem_entropy_transport u
    (tripleAB (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleAB A B C) ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm)
    (Fintype.equivFin C).symm (by ext i <;> rfl) hρ
  have hBC := subsystem_entropy_transport u
    (tripleBC (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleBC A B C) ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)
    (Fintype.equivFin A).symm (by ext i <;> rfl) hρ
  have hB := subsystem_entropy_transport u
    (tripleB (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleB A B C) (Fintype.equivFin B).symm
    ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin C).symm)
    (by ext i <;> rfl) hρ
  rw [fin_reduceAB] at hAB
  rw [fin_reduceBC] at hBC
  rw [fin_reduceB] at hB
  rw [conditionalInformation_eq_entropies]
  unfold entropy tripleDeficit subsystemEntropy
  rw [hAB, hBC, hB, Quantum.entropy_reindex u hρ]
  rfl

theorem fin_triple_vector_defect {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : ρ.PosSemidef) :
    let R := ρ.submatrix (finToTriple (A := A) (B := B) (C := C)) finToTriple
    vectorAB R + vectorBC R - vectorB R - vectorABC R =
      Quantum.hsReindex finToTriple (tripleVectorDefect ρ) := by
  let u := finToTriple (A := A) (B := B) (C := C)
  have hAB := subsystemInformationVector_transport u
    (tripleAB (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleAB A B C) ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin B).symm)
    (Fintype.equivFin C).symm (by ext i <;> rfl) hρ
  have hBC := subsystemInformationVector_transport u
    (tripleBC (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleBC A B C) ((Fintype.equivFin B).symm.prodCongr (Fintype.equivFin C).symm)
    (Fintype.equivFin A).symm (by ext i <;> rfl) hρ
  have hB := subsystemInformationVector_transport u
    (tripleB (Fin (Fintype.card A)) (Fin (Fintype.card B)) (Fin (Fintype.card C)))
    (tripleB A B C) (Fintype.equivFin B).symm
    ((Fintype.equivFin A).symm.prodCongr (Fintype.equivFin C).symm)
    (by ext i <;> rfl) hρ
  rw [fin_vectorAB] at hAB
  rw [fin_vectorBC] at hBC
  rw [fin_vectorB] at hB
  change vectorAB _ + vectorBC _ - vectorB _ - Quantum.selfInformationVector _ = _
  rw [hAB, hBC, hB, Quantum.selfInformationVector_reindex u hρ]
  simp only [tripleVectorDefect, Quantum.hsReindex_sub, Quantum.hsReindex_add]
  rfl

end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
