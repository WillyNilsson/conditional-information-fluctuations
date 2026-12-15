module

public import EntropyFluctuation.TensorSubsystems

@[expose] public section

/-! Canonical pairwise subsystem witnesses for a single tensor-product
state. These are constructed from subsystem predicates, and every needed
coherence with the three-region union state is proved exactly. -/
namespace EntropyFluctuation.CanonicalCuts
open TensorIndex TensorSubsystems
open scoped Classical
noncomputable section

variable {Sites : Type*} (D : Sites → Type*)

abbrev RegionA (p q : Sites → Prop) := BasisOn D (fun i => p i ∧ ¬q i)
abbrev RegionB (p q : Sites → Prop) := BasisOn D (fun i => p i ∧ q i)
abbrev RegionC (p q : Sites → Prop) := BasisOn D (fun i => q i ∧ ¬p i)
abbrev RegionO (p q : Sites → Prop) := BasisOn D (fun i => ¬(p i ∨ q i))

/-- The actual union/complement split with the union basis canonically
arranged as the exclusive/intersection/exclusive triple. -/
def unionFactor (p q : Sites → Prop) :
    (∀ i, D i) ≃ (RegionA D p q × RegionB D p q × RegionC D p q) × RegionO D p q :=
  (splitIndex D (fun i => p i ∨ q i)).trans
    (Equiv.prodCongr (unionSplit D p q) (Equiv.refl _))

/-- The first cut is exactly AB of the actual union state, including all
complement coordinates. -/
theorem union_X_coherence (p q : Sites → Prop) :
    composeFactor (unionFactor D p q)
      (Equiv.prodAssoc (RegionA D p q) (RegionB D p q) (RegionC D p q)).symm =
    (splitIndex D p).trans
      (Equiv.prodCongr (cutXSplit D p q) (complementXSplit D p q)) := by
  ext z <;> rfl

/-- The second cut is exactly BC of the same actual union state. -/
theorem union_Y_coherence (p q : Sites → Prop) :
    composeFactor (unionFactor D p q)
      (Equiv.prodComm (RegionA D p q) (RegionB D p q × RegionC D p q)) =
    (splitIndex D q).trans
      (Equiv.prodCongr (cutYSplit D p q) (complementYSplit D p q)) := by
  ext z <;> rfl

/-- The intersection is exactly B of the actual union state. The only
additional map reassociates complementary coordinates. -/
theorem union_I_coherence (p q : Sites → Prop) :
    (composeFactor (unionFactor D p q)
      (swapFirstTwo (RegionA D p q) (RegionB D p q) (RegionC D p q))).trans
        (Equiv.prodCongr (Equiv.refl (RegionB D p q))
          (Equiv.prodAssoc (RegionA D p q) (RegionC D p q) (RegionO D p q))) =
    (splitIndex D (fun i => p i ∧ q i)).trans
      (Equiv.prodCongr (Equiv.refl _) (complementISplit D p q)) := by
  ext z <;> rfl

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
