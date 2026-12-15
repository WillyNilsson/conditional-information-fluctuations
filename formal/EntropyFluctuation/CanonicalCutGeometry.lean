module

public import EntropyFluctuation.CanonicalTensorFactors
public import EntropyFluctuation.SubsystemObservables
public import EntropyFluctuation.TripleGeometry

@[expose] public section

/-! One canonical information-vector field for all subsystems of one actual
finite tensor-product state. Pairwise identities are proved from coordinate
restrictions and finite partial traces, not supplied as consistency witnesses. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

/-- The real Hilbert structure used for covariance is exactly the real
part of the complex Hilbert--Schmidt inner product. -/
theorem hs_real_inner {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    inner ℝ v w = (inner ℂ v w).re := by
  simp only [PiLp.inner_apply, real_inner_eq_re_inner]
  change (∑ i, (inner ℂ (v i) (w i)).re) = (∑ i, inner ℂ (v i) (w i)).re
  exact (Complex.re_sum _ _).symm

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]

/-- The actual entropy of a subsystem of a fixed tensor-product state. -/
def cutEntropy (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (p : Sites → Prop) : ℝ :=
  subsystemEntropy (splitIndex D p) ρ

/-- All subsystem information vectors act on the same global square-root
state and therefore belong to one common Hilbert space. -/
def cutVector (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (p : Sites → Prop) :
    EuclideanSpace ℂ ((∀ i, D i) × (∀ i, D i)) :=
  subsystemInformationVector (splitIndex D p) ρ

/-- The actual entropy submodularity deficit for two subsystem predicates. -/
def cutDeficit (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (p q : Sites → Prop) : ℝ :=
  cutEntropy D ρ p + cutEntropy D ρ q - cutEntropy D ρ (fun i => p i ∧ q i) -
    cutEntropy D ρ (fun i => p i ∨ q i)

/-- The first cut observable is the AB observable of the actual union state. -/
theorem observable_X (p q : Sites → Prop) {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ}
    (hρ : ρ.IsHermitian) :
    observable (splitIndex D p) ρ = embed (unionFactor D p q)
      (observable (tripleAB (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ)) := by
  rw [← observable_compose]
  change observable (splitIndex D p) ρ =
    observable (composeFactor (unionFactor D p q)
      (Equiv.prodAssoc (RegionA D p q) (RegionB D p q) (RegionC D p q)).symm) ρ
  rw [union_X_coherence]
  exact (observable_change_factors _ _ _ hρ).symm

/-- The second cut observable is the BC observable of the same union state. -/
theorem observable_Y (p q : Sites → Prop) {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ}
    (hρ : ρ.IsHermitian) :
    observable (splitIndex D q) ρ = embed (unionFactor D p q)
      (observable (tripleBC (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ)) := by
  rw [← observable_compose]
  change observable (splitIndex D q) ρ =
    observable (composeFactor (unionFactor D p q)
      (Equiv.prodComm (RegionA D p q) (RegionB D p q × RegionC D p q))) ρ
  rw [union_Y_coherence]
  exact (observable_change_factors _ _ _ hρ).symm

/-- The intersection observable is the B observable of the same union state. -/
theorem observable_intersection (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.IsHermitian) :
    observable (splitIndex D (fun i => p i ∧ q i)) ρ = embed (unionFactor D p q)
      (observable (tripleB (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ)) := by
  rw [← observable_compose]
  have h₁ := observable_change_factors
    (composeFactor (unionFactor D p q)
      (swapFirstTwo (RegionA D p q) (RegionB D p q) (RegionC D p q)))
    (Equiv.refl (RegionB D p q))
    (Equiv.prodAssoc (RegionA D p q) (RegionC D p q) (RegionO D p q)) hρ
  rw [union_I_coherence] at h₁
  have h₂ := observable_change_factors (splitIndex D (fun i => p i ∧ q i))
    (Equiv.refl (RegionB D p q)) (complementISplit D p q) hρ
  convert! h₂.symm.trans h₁

/-- The union observable is the full self-information observable of the
same union marginal. -/
theorem observable_union (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.IsHermitian) :
    observable (splitIndex D (fun i => p i ∨ q i)) ρ = embed (unionFactor D p q)
      (Quantum.centeredSelfInformation (reduce (unionFactor D p q) ρ)
        (-(reduce (unionFactor D p q) ρ * CFC.log (reduce (unionFactor D p q) ρ)).trace.re)) := by
  have h := (observable_change_factors (splitIndex D (fun i => p i ∨ q i))
    (unionSplit D p q) (Equiv.refl (RegionO D p q)) hρ).symm
  unfold observable at h ⊢
  unfold unionFactor
  convert h

/-- All four canonical entropies are exactly the entropies of the three
regions inside their actual union marginal. -/
theorem entropy_deficit_eq (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.IsHermitian) :
    cutDeficit D ρ p q = tripleDeficit (reduce (unionFactor D p q) ρ) := by
  have hX := entropy_change_factors (splitIndex D p)
    (cutXSplit D p q) (complementXSplit D p q) hρ
  have hY := entropy_change_factors (splitIndex D q)
    (cutYSplit D p q) (complementYSplit D p q) hρ
  have hI := entropy_change_factors (splitIndex D (fun i => p i ∧ q i))
    (Equiv.refl (RegionB D p q)) (complementISplit D p q) hρ
  have hIc := entropy_change_factors
    (composeFactor (unionFactor D p q)
      (swapFirstTwo (RegionA D p q) (RegionB D p q) (RegionC D p q)))
    (Equiv.refl (RegionB D p q))
    (Equiv.prodAssoc (RegionA D p q) (RegionC D p q) (RegionO D p q)) hρ
  rw [union_I_coherence] at hIc
  have hU := entropy_change_factors (splitIndex D (fun i => p i ∨ q i))
    (unionSplit D p q) (Equiv.refl (RegionO D p q)) hρ
  rw [← union_X_coherence, ← reduce_compose] at hX
  rw [← union_Y_coherence, ← reduce_compose] at hY
  have hIB := hI.symm.trans hIc
  rw [← reduce_compose] at hIB
  have hx : cutEntropy D ρ p =
      subsystemEntropy (tripleAB (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ) := by
    unfold cutEntropy subsystemEntropy
    convert hX.symm
    all_goals rfl
  have hy : cutEntropy D ρ q =
      subsystemEntropy (tripleBC (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ) := by
    unfold cutEntropy subsystemEntropy
    convert hY.symm
    all_goals rfl
  have hi : cutEntropy D ρ (fun i => p i ∧ q i) =
      subsystemEntropy (tripleB (RegionA D p q) (RegionB D p q) (RegionC D p q))
        (reduce (unionFactor D p q) ρ) := by
    unfold cutEntropy subsystemEntropy
    convert hIB
    all_goals rfl
  have hu : cutEntropy D ρ (fun i => p i ∨ q i) =
      ConditionalTraceMass.entropy (reduce (unionFactor D p q) ρ) := by
    unfold cutEntropy subsystemEntropy ConditionalTraceMass.entropy unionFactor
    convert hU.symm
  unfold cutDeficit tripleDeficit
  rw [hx, hy, hi, hu]
  congr!

/-- The entire global four-cut vector defect has exactly the norm of the
actual conditional-information defect in the union state. -/
theorem vector_defect_norm_eq (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosSemidef) :
    ‖cutVector D ρ p + cutVector D ρ q - cutVector D ρ (fun i => p i ∧ q i) -
      cutVector D ρ (fun i => p i ∨ q i)‖ =
    ‖tripleVectorDefect (reduce (unionFactor D p q) ρ)‖ := by
  let e := unionFactor D p q
  let σ := reduce e ρ
  let A := observable (tripleAB (RegionA D p q) (RegionB D p q) (RegionC D p q)) σ
  let B := observable (tripleBC (RegionA D p q) (RegionB D p q) (RegionC D p q)) σ
  let C := observable (tripleB (RegionA D p q) (RegionB D p q) (RegionC D p q)) σ
  let U := Quantum.centeredSelfInformation σ (-(σ * CFC.log σ).trace.re)
  have hx : cutVector D ρ p = Quantum.hsVector (embed e A * CFC.sqrt ρ) := by
    have h := congrArg (fun M => Quantum.hsVector (M * CFC.sqrt ρ))
      (observable_X D p q hρ.isHermitian)
    unfold observable at h
    unfold cutVector subsystemInformationVector
    convert h
    rfl
  have hy : cutVector D ρ q = Quantum.hsVector (embed e B * CFC.sqrt ρ) := by
    have h := congrArg (fun M => Quantum.hsVector (M * CFC.sqrt ρ))
      (observable_Y D p q hρ.isHermitian)
    unfold observable at h
    unfold cutVector subsystemInformationVector
    convert h
    rfl
  have hi : cutVector D ρ (fun i => p i ∧ q i) =
      Quantum.hsVector (embed e C * CFC.sqrt ρ) := by
    have h := congrArg (fun M => Quantum.hsVector (M * CFC.sqrt ρ))
      (observable_intersection D p q hρ.isHermitian)
    unfold observable at h
    unfold cutVector subsystemInformationVector
    convert h
    rfl
  have hu : cutVector D ρ (fun i => p i ∨ q i) =
      Quantum.hsVector (embed e U * CFC.sqrt ρ) := by
    have h := congrArg (fun M => Quantum.hsVector (M * CFC.sqrt ρ))
      (observable_union D p q hρ.isHermitian)
    unfold observable at h
    unfold cutVector subsystemInformationVector
    convert h
  rw [hx, hy, hi, hu]
  unfold tripleVectorDefect
  simp only [informationVector_eq, Quantum.selfInformationVector]
  convert embedded_four_norm e hρ A B C U
    (observable_hermitian _ _) (observable_hermitian _ _) (observable_hermitian _ _)
    (Quantum.centeredSelfInformation_hermitian _ _)

/-- Nested cut covariances are exactly real in the common global Hilbert
space. This follows from the actual iterated partial trace. -/
theorem nested_covariance_real (p q : Sites → Prop) (hpq : ∀ i, p i → q i)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosSemidef) :
    (inner ℂ (cutVector D ρ p) (cutVector D ρ q)).im = 0 := by
  have hc : (splitIndex D p).trans
      ((Equiv.refl (BasisOn D p)).prodCongr (outsideSplit D p q hpq)) =
      composeFactor (splitIndex D q) (nestedSplit D p q hpq) :=
    nested_coherence D p q hpq
  have ho := observable_change_factors (splitIndex D p)
    (Equiv.refl (BasisOn D p)) (outsideSplit D p q hpq) hρ.isHermitian
  rw [hc, observable_compose] at ho
  unfold cutVector
  rw [informationVector_eq (splitIndex D p), ← ho]
  exact subsystem_self_covariance_real (splitIndex D q) hρ (observable_hermitian _ _)

/-- The covariance compressed by the spectral theorem is the actual real
part of the centered quantum covariance, not a separately postulated Gram
matrix. -/
theorem real_covariance_trace (p q : Sites → Prop)
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosSemidef) :
    inner ℝ (cutVector D ρ p) (cutVector D ρ q) =
      (ρ * (observable (splitIndex D p) ρ * observable (splitIndex D q) ρ)).trace.re := by
  rw [hs_real_inner]
  unfold cutVector
  simp only [informationVector_eq]
  rw [Quantum.action_inner _ hρ (observable_hermitian _ _)]

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
