module

public import Mathlib.Order.Birkhoff
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Quantitative valuation stability on actual lower sets of a finite poset,
with transport through Mathlib's proved finite Birkhoff representation.
The reconstruction and its error bound are conclusions, not assumptions. -/
namespace EntropyFluctuation.LatticeStability
open Finset
open scoped Classical
noncomputable section

variable {P E : Type*} [PartialOrder P] [Fintype P]
variable [NormedAddCommGroup E]

/-- The strict principal ideal, as a lower set. -/
def strictPrincipal (a : P) : LowerSet P := (LowerSet.Iic a).erase a

/-- Number of elements in a lower set. -/
def lowerCard (s : LowerSet P) : ℕ := (s : Set P).toFinset.card

/-- An explicit additive model on the ideals of a finite poset. -/
def lowerModel (f : LowerSet P → E) (s : LowerSet P) : E :=
  f ⊥ + ∑ a ∈ (s : Set P).toFinset,
    (f (LowerSet.Iic a) - f (strictPrincipal a))

private theorem erase_finset_of_max (s : LowerSet P) (a : P)
    (hmax : ∀ x ∈ s, a ≤ x → x = a) :
    ((s.erase a : LowerSet P) : Set P).toFinset = (s : Set P).toFinset.erase a := by
  classical
  ext x
  simp only [Set.mem_toFinset, Finset.mem_erase]
  change (x ∈ s ∧ ¬a ≤ x) ↔ (x ≠ a ∧ x ∈ s)
  constructor
  · rintro ⟨hx, hna⟩
    exact ⟨fun h => hna (h ▸ le_rfl), hx⟩
  · rintro ⟨hne, hx⟩
    exact ⟨hx, fun hax => hne (hmax x hx hax)⟩

omit [Fintype P] in
private theorem erase_inf_principal (s : LowerSet P) (a : P) (ha : a ∈ s) :
    s.erase a ⊓ LowerSet.Iic a = strictPrincipal a := by
  ext x
  change ((x ∈ s ∧ ¬a ≤ x) ∧ x ≤ a) ↔ (x ≤ a ∧ ¬a ≤ x)
  exact ⟨fun h => ⟨h.2, h.1.2⟩,
    fun h => ⟨⟨s.lower h.1 ha, h.2⟩, h.1⟩⟩

private theorem model_erase (f : LowerSet P → E) (s : LowerSet P) (a : P)
    (ha : a ∈ s) (hmax : ∀ x ∈ s, a ≤ x → x = a) :
    lowerModel f s = lowerModel f (s.erase a) +
      f (LowerSet.Iic a) - f (strictPrincipal a) := by
  classical
  have haF : a ∈ (s : Set P).toFinset := Set.mem_toFinset.mpr ha
  have hf := erase_finset_of_max s a hmax
  have he : (s : Set P).toFinset = insert a ((s.erase a : LowerSet P) : Set P).toFinset := by
    rw [hf, Finset.insert_erase haF]
  have hn : a ∉ ((s.erase a : LowerSet P) : Set P).toFinset := by rw [hf]; simp
  unfold lowerModel
  rw [he, sum_insert hn]
  abel

/-- Quantitative modular stability on all actual ideals of a finite poset.
The model is constructed from principal ideals and their unique lower covers. -/
theorem lowerModel_error (f : LowerSet P → E) (δ : ℝ)
    (hmod : ∀ s t : LowerSet P,
      ‖f s + f t - f (s ⊓ t) - f (s ⊔ t)‖ ≤ δ)
    (s : LowerSet P) :
    ‖f s - lowerModel f s‖ ≤ ((lowerCard s - 1 : ℕ) : ℝ) * δ := by
  classical
  let : Finite (LowerSet P) :=
    Finite.of_injective (fun t : LowerSet P => (t : Set P)) SetLike.coe_injective
  apply WellFoundedLT.induction s
  clear s
  intro s ih
  by_cases hs : s = ⊥
  · subst s
    simp [lowerModel, lowerCard]
  obtain ⟨a, ha, hmax'⟩ :=
    (s : Set P).toFinite.exists_maximal (LowerSet.coe_nonempty.mpr hs)
  have hmax : ∀ x ∈ s, a ≤ x → x = a := by
    intro x hx hax
    exact le_antisymm (hmax' hx hax) hax
  have haF : a ∈ (s : Set P).toFinset := Set.mem_toFinset.mpr ha
  have hfin := erase_finset_of_max s a hmax
  have hjoin : s.erase a ⊔ LowerSet.Iic a = s := LowerSet.erase_sup_Iic ha hmax
  have hmeet := erase_inf_principal s a ha
  have hc : lowerCard (s.erase a) = lowerCard s - 1 := by
    unfold lowerCard
    rw [hfin, card_erase_of_mem haF]
  by_cases hr : s.erase a = ⊥
  · have hp : LowerSet.Iic a = s := by simpa [hr] using hjoin
    have hl : strictPrincipal a = ⊥ := by simp only [strictPrincipal, hp, hr]
    have he : lowerModel f s = f s := by
      rw [model_erase f s a ha hmax, hr, hp, hl]
      simp [lowerModel]
    have hcard : lowerCard s = 1 := by
      have hz : lowerCard (s.erase a) = 0 := by simp [hr, lowerCard]
      have hn : 0 < lowerCard s := card_pos.mpr ⟨a, haF⟩
      omega
    rw [he, hcard]
    simp
  · have ihs := ih (s.erase a) (LowerSet.erase_lt.mpr ha)
    have hb := hmod (s.erase a) (LowerSet.Iic a)
    rw [hmeet, hjoin] at hb
    have hstep : ‖f s - (f (s.erase a) + f (LowerSet.Iic a) -
        f (strictPrincipal a))‖ ≤ δ := by
      have he : f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a)) =
          -(f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a) - f s) := by abel
      simpa only [he, norm_neg] using hb
    have hn : 0 < lowerCard (s.erase a) := by
      apply card_pos.mpr
      exact Set.toFinset_nonempty.mpr (LowerSet.coe_nonempty.mpr hr)
    have hcount : lowerCard s - 1 = (lowerCard (s.erase a) - 1) + 1 := by omega
    have he : f s - lowerModel f s =
        (f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a))) +
        (f (s.erase a) - lowerModel f (s.erase a)) := by
      rw [model_erase f s a ha hmax]
      abel
    rw [he]
    calc
      _ ≤ ‖f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a))‖ +
          ‖f (s.erase a) - lowerModel f (s.erase a)‖ := norm_add_le _ _
      _ ≤ δ + ((lowerCard (s.erase a) - 1 : ℕ) : ℝ) * δ := add_le_add hstep ihs
      _ = ((lowerCard s - 1 : ℕ) : ℝ) * δ := by
        rw [hcount, Nat.cast_add, Nat.cast_one]
        ring


/-- A two-block Cauchy--Schwarz estimate that also covers a block of size zero. -/
theorem weighted_pair_bound (a b k A B : ℝ)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hk : 0 ≤ k)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ^ 2 ≤ k * A) (hb : b ^ 2 ≤ B) :
    (a + b) ^ 2 ≤ (k + 1) * (A + B) := by
  have hprod : a ^ 2 * b ^ 2 ≤ (k * A) * B :=
    mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hk hA)
  have hcross : 2 * a * b ≤ A + k * B := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (A - k * B)]
  nlinarith

/-- Nonuniform reconstruction from actual submodular scalar deficits. The
entropy certificate is proved nonnegative, and its telescoping expression
is the model of the scalar function minus the original value. -/
theorem lowerModel_nonuniform (f : LowerSet P → E) (H : LowerSet P → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsub : ∀ s t : LowerSet P, 0 ≤ H s + H t - H (s ⊓ t) - H (s ⊔ t))
    (hdefect : ∀ s t : LowerSet P,
      ‖f s + f t - f (s ⊓ t) - f (s ⊔ t)‖ ^ 2 ≤
        c * (H s + H t - H (s ⊓ t) - H (s ⊔ t)))
    (s : LowerSet P) :
    0 ≤ lowerModel H s - H s ∧
      ‖f s - lowerModel f s‖ ^ 2 ≤
        ((lowerCard s - 1 : ℕ) : ℝ) * c * (lowerModel H s - H s) := by
  classical
  let : Finite (LowerSet P) :=
    Finite.of_injective (fun t : LowerSet P => (t : Set P)) SetLike.coe_injective
  apply WellFoundedLT.induction s
  clear s
  intro s ih
  by_cases hs : s = ⊥
  · subst s
    simp [lowerModel, lowerCard]
  obtain ⟨a, ha, hmax'⟩ :=
    (s : Set P).toFinite.exists_maximal (LowerSet.coe_nonempty.mpr hs)
  have hmax : ∀ x ∈ s, a ≤ x → x = a := by
    intro x hx hax
    exact le_antisymm (hmax' hx hax) hax
  have haF : a ∈ (s : Set P).toFinset := Set.mem_toFinset.mpr ha
  have hfin := erase_finset_of_max s a hmax
  have hjoin : s.erase a ⊔ LowerSet.Iic a = s := LowerSet.erase_sup_Iic ha hmax
  have hmeet := erase_inf_principal s a ha
  have hcard : lowerCard (s.erase a) = lowerCard s - 1 := by
    unfold lowerCard
    rw [hfin, card_erase_of_mem haF]
  by_cases hr : s.erase a = ⊥
  · have hp : LowerSet.Iic a = s := by simpa [hr] using hjoin
    have hl : strictPrincipal a = ⊥ := by simp only [strictPrincipal, hp, hr]
    have he (g : LowerSet P → E) : lowerModel g s = g s := by
      rw [model_erase g s a ha hmax, hr, hp, hl]
      simp [lowerModel]
    have heH : lowerModel H s = H s := by
      rw [model_erase H s a ha hmax, hr, hp, hl]
      simp [lowerModel]
    rw [he f, heH]
    simp
  · obtain ⟨ihnonneg, ihbound⟩ := ih (s.erase a) (LowerSet.erase_lt.mpr ha)
    let d := H (s.erase a) + H (LowerSet.Iic a) - H (strictPrincipal a) - H s
    have hd : 0 ≤ d := by
      simpa only [hmeet, hjoin] using hsub (s.erase a) (LowerSet.Iic a)
    have hstep : ‖f s - (f (s.erase a) + f (LowerSet.Iic a) -
        f (strictPrincipal a))‖ ^ 2 ≤ c * d := by
      have hb := hdefect (s.erase a) (LowerSet.Iic a)
      rw [hmeet, hjoin] at hb
      have he : f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a)) =
          -(f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a) - f s) := by abel
      simpa only [he, norm_neg] using hb
    have hcert : lowerModel H s - H s =
        (lowerModel H (s.erase a) - H (s.erase a)) + d := by
      rw [model_erase H s a ha hmax]
      dsimp [d]
      ring
    have hn : 0 < lowerCard (s.erase a) := by
      apply card_pos.mpr
      exact Set.toFinset_nonempty.mpr (LowerSet.coe_nonempty.mpr hr)
    have hcount : lowerCard s - 1 = (lowerCard (s.erase a) - 1) + 1 := by omega
    have he : f s - lowerModel f s =
        (f (s.erase a) - lowerModel f (s.erase a)) +
        (f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a))) := by
      rw [model_erase f s a ha hmax]
      abel
    refine ⟨by rw [hcert]; exact add_nonneg ihnonneg hd, ?_⟩
    rw [he]
    calc
      _ ≤ (‖f (s.erase a) - lowerModel f (s.erase a)‖ +
          ‖f s - (f (s.erase a) + f (LowerSet.Iic a) - f (strictPrincipal a))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ (((lowerCard (s.erase a) - 1 : ℕ) : ℝ) + 1) *
          (c * (lowerModel H (s.erase a) - H (s.erase a)) + c * d) := by
        apply weighted_pair_bound _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
          (Nat.cast_nonneg _) (mul_nonneg hc ihnonneg) (mul_nonneg hc hd)
          (by simpa only [mul_assoc] using ihbound) hstep
      _ = _ := by
        rw [hcount, Nat.cast_add, Nat.cast_one, hcert]
        ring

section ModelSpace
variable [Module ℝ E]

/-- The baseline and one increment per poset element. -/
def modelGenerator (f : LowerSet P → E) : Option P → E
  | none => f ⊥
  | some a => f (LowerSet.Iic a) - f (strictPrincipal a)

/-- The actual real submodule containing every model vector. -/
def modelSpace (f : LowerSet P → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (modelGenerator f))

instance modelSpace_finiteDimensional (f : LowerSet P → E) :
    FiniteDimensional ℝ (modelSpace f) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- All reconstructed vectors belong to the same explicit real submodule. -/
theorem lowerModel_mem_modelSpace (f : LowerSet P → E) (s : LowerSet P) :
    lowerModel f s ∈ modelSpace f := by
  unfold lowerModel
  apply Submodule.add_mem
  · exact Submodule.subset_span ⟨none, rfl⟩
  · apply Submodule.sum_mem
    intro a _
    exact Submodule.subset_span ⟨some a, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The model has at most one real dimension per poset element plus baseline. -/
theorem modelSpace_finrank (f : LowerSet P → E) :
    Module.finrank ℝ (modelSpace f) ≤ Fintype.card P + 1 := by
  have h := finrank_range_le_card (R := ℝ) (modelGenerator f)
  simpa [modelSpace, Set.finrank] using h

end ModelSpace

omit [Fintype P] in
private theorem inter_principal_le_strict (p q : P) (hnot : ¬p ≤ q) :
    LowerSet.Iic p ⊓ LowerSet.Iic q ≤ strictPrincipal p := by
  intro x hx
  change (x ≤ p ∧ x ≤ q) at hx
  change x ≤ p ∧ ¬p ≤ x
  exact ⟨hx.1, fun hpx => hnot (hpx.trans hx.2)⟩

/-- Embedding the ideal lattice into subsets of H requires at least one
coordinate of H for each poset element. This proves the helper-count bound. -/
theorem card_le_of_lowerSet_embedding {H : Type*} [Fintype H]
    (e : LatticeHom (LowerSet P) (Finset H)) (he : Function.Injective e) :
    Fintype.card P ≤ Fintype.card H := by
  classical
  have hw : ∀ a : P, ∃ z : H,
      z ∈ e (LowerSet.Iic a) ∧ z ∉ e (strictPrincipal a) := by
    intro a
    by_contra hn
    have hs : e (LowerSet.Iic a) ≤ e (strictPrincipal a) := by
      intro z hz
      by_contra hz'
      exact hn ⟨z, hz, hz'⟩
    have hp : strictPrincipal a ≤ LowerSet.Iic a := LowerSet.erase_le
    have hi : LowerSet.Iic a = strictPrincipal a :=
      he (le_antisymm hs (OrderHomClass.mono e hp))
    have ha : a ∈ LowerSet.Iic a := le_rfl
    rw [hi] at ha
    exact ha.2 le_rfl
  let g : P → H := fun a => Classical.choose (hw a)
  have hg (a : P) : g a ∈ e (LowerSet.Iic a) ∧ g a ∉ e (strictPrincipal a) :=
    Classical.choose_spec (hw a)
  apply Fintype.card_le_of_injective g
  intro p q hpq
  by_contra hne
  have hi : g p ∈ e (LowerSet.Iic p ⊓ LowerSet.Iic q) := by
    rw [map_inf e]
    exact Finset.mem_inter.mpr ⟨(hg p).1, by simpa only [hpq] using (hg q).1⟩
  by_cases hp : p ≤ q
  · have hq : ¬q ≤ p := fun h => hne (le_antisymm hp h)
    have hl : LowerSet.Iic p ⊓ LowerSet.Iic q ≤ strictPrincipal q := by
      rw [inf_comm]
      exact inter_principal_le_strict q p hq
    have hz := OrderHomClass.mono e hl hi
    exact (hg q).2 (by simpa only [hpq] using hz)
  · exact (hg p).2 (OrderHomClass.mono e (inter_principal_le_strict p q hp) hi)

section Distributive
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

/-- The canonical Birkhoff poset of nonbottom join-irreducibles. -/
abbrev Irreducibles (L : Type*) [SemilatticeSup L] := {a : L // SupIrred a}

/-- The model on an arbitrary finite distributive lattice, using the proved
Birkhoff order isomorphism rather than assuming a representation. -/
def latticeModel (f : L → E) (x : L) : E :=
  lowerModel (f ∘ (OrderIso.lowerSetSupIrred (α := L)).symm)
    (OrderIso.lowerSetSupIrred x)

/-- Actual number of join-irreducibles below a lattice element. -/
def irreducibleCard (x : L) : ℕ := lowerCard (OrderIso.lowerSetSupIrred x)

/-- Full finite distributive-lattice stability, with the actual Birkhoff
representation supplied by Mathlib's kernel-checked theorem. -/
theorem finite_distributive_error (f : L → E) (δ : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ)
    (x : L) :
    ‖f x - latticeModel f x‖ ≤ ((irreducibleCard x - 1 : ℕ) : ℝ) * δ := by
  classical
  let e := OrderIso.lowerSetSupIrred (α := L)
  have hm : ∀ s t : LowerSet (Irreducibles L),
      ‖(f ∘ e.symm) s + (f ∘ e.symm) t - (f ∘ e.symm) (s ⊓ t) -
        (f ∘ e.symm) (s ⊔ t)‖ ≤ δ := by
    intro s t
    simpa only [Function.comp_apply, e.symm.map_inf, e.symm.map_sup] using
      hmod (e.symm s) (e.symm t)
  have h := lowerModel_error (f ∘ e.symm) δ hm (e x)
  simpa only [Function.comp_apply, e.symm_apply_apply, latticeModel,
    irreducibleCard, e] using h


/-- The order-independent nonuniform entropy certificate on an arbitrary
finite distributive lattice, with its Birkhoff representation proved. -/
theorem finite_distributive_nonuniform (f : L → E) (H : L → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsub : ∀ x y : L, 0 ≤ H x + H y - H (x ⊓ y) - H (x ⊔ y))
    (hdefect : ∀ x y : L,
      ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ^ 2 ≤
        c * (H x + H y - H (x ⊓ y) - H (x ⊔ y)))
    (x : L) :
    0 ≤ latticeModel H x - H x ∧
      ‖f x - latticeModel f x‖ ^ 2 ≤
        ((irreducibleCard x - 1 : ℕ) : ℝ) * c * (latticeModel H x - H x) := by
  classical
  let e := OrderIso.lowerSetSupIrred (α := L)
  have hs : ∀ s t : LowerSet (Irreducibles L),
      0 ≤ (H ∘ e.symm) s + (H ∘ e.symm) t - (H ∘ e.symm) (s ⊓ t) -
        (H ∘ e.symm) (s ⊔ t) := by
    intro s t
    simpa only [Function.comp_apply, e.symm.map_inf, e.symm.map_sup] using
      hsub (e.symm s) (e.symm t)
  have hd : ∀ s t : LowerSet (Irreducibles L),
      ‖(f ∘ e.symm) s + (f ∘ e.symm) t - (f ∘ e.symm) (s ⊓ t) -
        (f ∘ e.symm) (s ⊔ t)‖ ^ 2 ≤
      c * ((H ∘ e.symm) s + (H ∘ e.symm) t - (H ∘ e.symm) (s ⊓ t) -
        (H ∘ e.symm) (s ⊔ t)) := by
    intro s t
    simpa only [Function.comp_apply, e.symm.map_inf, e.symm.map_sup] using
      hdefect (e.symm s) (e.symm t)
  have h := lowerModel_nonuniform (f ∘ e.symm) (H ∘ e.symm) c hc hs hd (e x)
  simpa only [Function.comp_apply, e.symm_apply_apply, latticeModel,
    irreducibleCard, e] using h

/-- A finite distributive lattice embedded in a helper powerset has no more
join-irreducibles than helpers. The representation and injection are proved. -/
theorem irreducible_card_le {H : Type*} [Fintype H]
    (e : LatticeHom L (Finset H)) (he : Function.Injective e) :
    Fintype.card (Irreducibles L) ≤ Fintype.card H := by
  classical
  let b := OrderIso.lowerSetSupIrred (α := L)
  let emb : LatticeHom (LowerSet (Irreducibles L)) (Finset H) := {
    toFun := fun s => e (b.symm s)
    map_sup' := by intro s t; simp only [b.symm.map_sup, map_sup e]
    map_inf' := by intro s t; simp only [b.symm.map_inf, map_inf e]
  }
  exact card_le_of_lowerSet_embedding emb (he.comp b.symm.injective)

variable [Module ℝ E]

/-- A common, explicitly constructed low-dimensional subspace approximates
every value on a finite distributive lattice simultaneously. -/
theorem finite_distributive_approximation (f : L → E) (δ : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
      Module.finrank ℝ S ≤ Fintype.card (Irreducibles L) + 1 ∧
      ∀ x : L, ∃ y ∈ S,
        ‖f x - y‖ ≤ ((irreducibleCard x - 1 : ℕ) : ℝ) * δ := by
  classical
  let e := OrderIso.lowerSetSupIrred (α := L)
  refine ⟨modelSpace (f ∘ e.symm), inferInstance,
    modelSpace_finrank (f ∘ e.symm), ?_⟩
  intro x
  refine ⟨latticeModel f x, ?_, finite_distributive_error f δ hmod x⟩
  exact lowerModel_mem_modelSpace (f ∘ e.symm) (e x)

/-- The actual helper-count formulation: one real approximation space of
at most |H|+1 dimensions works simultaneously for the embedded cut lattice. -/
theorem cut_lattice_approximation {H : Type*} [Fintype H]
    (e : LatticeHom L (Finset H)) (he : Function.Injective e)
    (f : L → E) (δ : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ) :
    ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
      Module.finrank ℝ S ≤ Fintype.card H + 1 ∧
      ∀ x : L, ∃ y ∈ S,
        ‖f x - y‖ ≤ ((irreducibleCard x - 1 : ℕ) : ℝ) * δ := by
  obtain ⟨S, hS, hdim, happrox⟩ := finite_distributive_approximation f δ hmod
  exact ⟨S, hS, hdim.trans (Nat.add_le_add_right (irreducible_card_le e he) 1), happrox⟩

end Distributive
end
end EntropyFluctuation.LatticeStability

end -- Palomar public export section
