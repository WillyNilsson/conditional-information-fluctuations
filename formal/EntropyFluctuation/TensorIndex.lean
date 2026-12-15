module

public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Canonical tensor-basis factorizations for arbitrary finite subsystems.
All coherence equalities are proved for the actual dependent-product basis;
no factorization witness is postulated. -/
namespace EntropyFluctuation.TensorIndex
open scoped Classical
noncomputable section

variable {Sites : Type*} (D : Sites → Type*)

/-- The basis of the tensor subsystem selected by predicate p. -/
abbrev BasisOn (p : Sites → Prop) := ∀ i : {i // p i}, D i.1

/-- The canonical subsystem/complement factorization. -/
def splitIndex (p : Sites → Prop) :
    (∀ i, D i) ≃ BasisOn D p × BasisOn D (fun i => ¬p i) :=
  Equiv.piEquivPiSubtypeProd p D

/-- A nested subsystem splits into its smaller subsystem and its difference. -/
def nestedSplit (p q : Sites → Prop) (hpq : ∀ i, p i → q i) :
    BasisOn D q ≃ BasisOn D p × BasisOn D (fun i => q i ∧ ¬p i) where
  toFun z := (fun i => z ⟨i.1, hpq i.1 i.2⟩, fun i => z ⟨i.1, i.2.1⟩)
  invFun z i := if h : p i.1 then z.1 ⟨i.1, h⟩ else z.2 ⟨i.1, i.2, h⟩
  left_inv z := by
    funext i
    dsimp
    split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.2]
    · funext i
      simp only [dite_eq_right i.2.2]

/-- The complement of a smaller subsystem splits into the intervening
region and the complement of the larger subsystem. -/
def outsideSplit (p q : Sites → Prop) (hpq : ∀ i, p i → q i) :
    BasisOn D (fun i => ¬p i) ≃
      BasisOn D (fun i => q i ∧ ¬p i) × BasisOn D (fun i => ¬q i) where
  toFun z := (fun i => z ⟨i.1, i.2.2⟩,
    fun i => z ⟨i.1, fun h => i.2 (hpq i.1 h)⟩)
  invFun z i := if h : q i.1 then z.1 ⟨i.1, h, i.2⟩ else z.2 ⟨i.1, h⟩
  left_inv z := by
    funext i
    dsimp
    split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i
      simp only [dite_eq_left i.2.1]
    · funext i
      simp only [dite_eq_right i.2]

/-- Canonical nested tensor decompositions agree exactly, including their
complement coordinates. This is the finite-index identity underlying
iterated partial traces and nested observable embeddings. -/
theorem nested_coherence (p q : Sites → Prop) (hpq : ∀ i, p i → q i) :
    (splitIndex D p).trans
        (Equiv.prodCongr (Equiv.refl _) (outsideSplit D p q hpq)) =
      ((splitIndex D q).trans
        (Equiv.prodCongr (nestedSplit D p q hpq) (Equiv.refl _))).trans
        (Equiv.prodAssoc _ _ _) := by
  ext z <;> rfl


/-- The basis is unchanged by a logically equivalent subsystem predicate. -/
def basisCongr (p q : Sites → Prop) (h : ∀ i, p i ↔ q i) :
    BasisOn D p ≃ BasisOn D q where
  toFun z i := z ⟨i.1, (h i.1).mpr i.2⟩
  invFun z i := z ⟨i.1, (h i.1).mp i.2⟩
  left_inv z := by funext i; rfl
  right_inv z := by funext i; rfl

/-- The first cut splits into its exclusive region and its intersection. -/
def cutXSplit (p q : Sites → Prop) :
    BasisOn D p ≃ BasisOn D (fun i => p i ∧ ¬q i) × BasisOn D (fun i => p i ∧ q i) where
  toFun z := (fun i => z ⟨i.1, i.2.1⟩, fun i => z ⟨i.1, i.2.1⟩)
  invFun z i := if hq : q i.1 then z.2 ⟨i.1, i.2, hq⟩ else z.1 ⟨i.1, i.2, hq⟩
  left_inv z := by funext i; dsimp; split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_right i.2.2]
    · funext i; simp only [dite_eq_left i.2.2]

/-- The second cut splits into its intersection and its exclusive region. -/
def cutYSplit (p q : Sites → Prop) :
    BasisOn D q ≃ BasisOn D (fun i => p i ∧ q i) × BasisOn D (fun i => q i ∧ ¬p i) where
  toFun z := (fun i => z ⟨i.1, i.2.2⟩, fun i => z ⟨i.1, i.2.1⟩)
  invFun z i := if hp : p i.1 then z.1 ⟨i.1, hp, i.2⟩ else z.2 ⟨i.1, i.2, hp⟩
  left_inv z := by funext i; dsimp; split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1]
    · funext i; simp only [dite_eq_right i.2.2]

/-- The union has its actual three-region tensor-product basis. -/
def unionSplit (p q : Sites → Prop) :
    BasisOn D (fun i => p i ∨ q i) ≃
      BasisOn D (fun i => p i ∧ ¬q i) ×
        BasisOn D (fun i => p i ∧ q i) × BasisOn D (fun i => q i ∧ ¬p i) where
  toFun z := (fun i => z ⟨i.1, Or.inl i.2.1⟩,
    fun i => z ⟨i.1, Or.inl i.2.1⟩, fun i => z ⟨i.1, Or.inr i.2.1⟩)
  invFun z i := if hp : p i.1 then
      if hq : q i.1 then z.2.1 ⟨i.1, hp, hq⟩ else z.1 ⟨i.1, hp, hq⟩
    else z.2.2 ⟨i.1, i.2.resolve_left hp, hp⟩
  left_inv z := by
    funext i
    dsimp
    split
    · split <;> rfl
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1, dite_eq_right i.2.2]
    · apply Prod.ext
      · funext i; simp only [dite_eq_left i.2.1, dite_eq_left i.2.2]
      · funext i; simp only [dite_eq_right i.2.2]

/-- The complement of X consists of the Y-exclusive region and the outside. -/
def complementXSplit (p q : Sites → Prop) :
    BasisOn D (fun i => ¬p i) ≃
      BasisOn D (fun i => q i ∧ ¬p i) × BasisOn D (fun i => ¬(p i ∨ q i)) where
  toFun z := (fun i => z ⟨i.1, i.2.2⟩,
    fun i => z ⟨i.1, fun h => i.2 (Or.inl h)⟩)
  invFun z i := if hq : q i.1 then z.1 ⟨i.1, hq, i.2⟩
    else z.2 ⟨i.1, fun h => h.elim i.2 hq⟩
  left_inv z := by funext i; dsimp; split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1]
    · funext i
      have hq : ¬q i.1 := fun h => i.2 (Or.inr h)
      simp only [dite_eq_right hq]

/-- The complement of Y consists of the X-exclusive region and the outside. -/
def complementYSplit (p q : Sites → Prop) :
    BasisOn D (fun i => ¬q i) ≃
      BasisOn D (fun i => p i ∧ ¬q i) × BasisOn D (fun i => ¬(p i ∨ q i)) where
  toFun z := (fun i => z ⟨i.1, i.2.2⟩,
    fun i => z ⟨i.1, fun h => i.2 (Or.inr h)⟩)
  invFun z i := if hp : p i.1 then z.1 ⟨i.1, hp, i.2⟩
    else z.2 ⟨i.1, fun h => h.elim hp i.2⟩
  left_inv z := by funext i; dsimp; split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1]
    · funext i
      have hp : ¬p i.1 := fun h => i.2 (Or.inl h)
      simp only [dite_eq_right hp]

/-- The complement of the intersection consists of the two exclusive
regions and the outside. -/
def complementISplit (p q : Sites → Prop) :
    BasisOn D (fun i => ¬(p i ∧ q i)) ≃
      BasisOn D (fun i => p i ∧ ¬q i) ×
        BasisOn D (fun i => q i ∧ ¬p i) × BasisOn D (fun i => ¬(p i ∨ q i)) where
  toFun z := (fun i => z ⟨i.1, fun h => i.2.2 h.2⟩,
    fun i => z ⟨i.1, fun h => i.2.2 h.1⟩,
    fun i => z ⟨i.1, fun h => i.2 (Or.inl h.1)⟩)
  invFun z i := if hp : p i.1 then z.1 ⟨i.1, hp, fun hq => i.2 ⟨hp,hq⟩⟩
    else if hq : q i.1 then z.2.1 ⟨i.1, hq, hp⟩
    else z.2.2 ⟨i.1, fun h => h.elim hp hq⟩
  left_inv z := by
    funext i
    dsimp
    split
    · rfl
    · split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1]
    · apply Prod.ext
      · funext i; simp only [dite_eq_right i.2.2, dite_eq_left i.2.1]
      · funext i
        have hp : ¬p i.1 := fun h => i.2 (Or.inl h)
        have hq : ¬q i.1 := fun h => i.2 (Or.inr h)
        simp only [dite_eq_right hp, dite_eq_right hq]

/-- The canonical four-region basis of a pair of cuts in the full system. -/
def fourRegions (p q : Sites → Prop) :
    (∀ i, D i) ≃ BasisOn D (fun i => p i ∧ ¬q i) ×
      BasisOn D (fun i => p i ∧ q i) ×
        BasisOn D (fun i => q i ∧ ¬p i) × BasisOn D (fun i => ¬(p i ∨ q i)) where
  toFun z := (fun i => z i.1, fun i => z i.1, fun i => z i.1, fun i => z i.1)
  invFun z i := if hp : p i then
      if hq : q i then z.2.1 ⟨i,hp,hq⟩ else z.1 ⟨i,hp,hq⟩
    else if hq : q i then z.2.2.1 ⟨i,hq,hp⟩
    else z.2.2.2 ⟨i,fun h => h.elim hp hq⟩
  left_inv z := by funext i; dsimp; split <;> split <;> rfl
  right_inv z := by
    apply Prod.ext
    · funext i; simp only [dite_eq_left i.2.1, dite_eq_right i.2.2]
    · apply Prod.ext
      · funext i; simp only [dite_eq_left i.2.1, dite_eq_left i.2.2]
      · apply Prod.ext
        · funext i; simp only [dite_eq_right i.2.2, dite_eq_left i.2.1]
        · funext i
          have hp : ¬p i.1 := fun h => i.2 (Or.inl h)
          have hq : ¬q i.1 := fun h => i.2 (Or.inr h)
          simp only [dite_eq_right hp, dite_eq_right hq]

/-- Swapping the first two factors in a right-associated triple. -/
def swapFirstTwo (A B C : Type*) : A × B × C ≃ B × A × C where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv z := by rcases z with ⟨a,b,c⟩; rfl
  right_inv z := by rcases z with ⟨b,a,c⟩; rfl

/-- Regrouping four tensor factors as the second cut and its complement. -/
def shuffleY (A B C R : Type*) : A × B × C × R ≃ (B × C) × A × R where
  toFun z := ((z.2.1,z.2.2.1),z.1,z.2.2.2)
  invFun z := (z.2.1,z.1.1,z.1.2,z.2.2)
  left_inv z := by rcases z with ⟨a,b,c,r⟩; rfl
  right_inv z := by rcases z with ⟨⟨b,c⟩,a,r⟩; rfl

/-- Regrouping four tensor factors as their first three and their last. -/
def splitLast (A B C R : Type*) : A × B × C × R ≃ (A × B × C) × R where
  toFun z := ((z.1,z.2.1,z.2.2.1),z.2.2.2)
  invFun z := (z.1.1,z.1.2.1,z.1.2.2,z.2)
  left_inv z := by rcases z with ⟨a,b,c,r⟩; rfl
  right_inv z := by rcases z with ⟨⟨a,b,c⟩,r⟩; rfl

/-- The X marginal and its complement use exactly the four-region factors. -/
theorem cutX_coherence (p q : Sites → Prop) :
    (splitIndex D p).trans (Equiv.prodCongr (cutXSplit D p q) (complementXSplit D p q)) =
      (fourRegions D p q).trans (Equiv.prodAssoc _ _ _).symm := by
  ext z <;> rfl

/-- The Y marginal and its complement use exactly the four-region factors. -/
theorem cutY_coherence (p q : Sites → Prop) :
    (splitIndex D q).trans (Equiv.prodCongr (cutYSplit D p q) (complementYSplit D p q)) =
      (fourRegions D p q).trans (shuffleY _ _ _ _) := by
  ext z <;> rfl

/-- The intersection's canonical complement is exactly the other three regions. -/
theorem intersection_coherence (p q : Sites → Prop) :
    (splitIndex D (fun i => p i ∧ q i)).trans
      (Equiv.prodCongr (Equiv.refl _) (complementISplit D p q)) =
      (fourRegions D p q).trans (swapFirstTwo _ _ _) := by
  ext z <;> rfl

/-- The union marginal has the actual three-region conditional-state basis. -/
theorem union_coherence (p q : Sites → Prop) :
    (splitIndex D (fun i => p i ∨ q i)).trans
      (Equiv.prodCongr (unionSplit D p q) (Equiv.refl _)) =
      (fourRegions D p q).trans (splitLast _ _ _ _) := by
  ext z <;> rfl

end
end EntropyFluctuation.TensorIndex

end -- Palomar public export section
