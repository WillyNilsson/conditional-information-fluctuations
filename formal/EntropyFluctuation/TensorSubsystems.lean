module

public import EntropyFluctuation.SharpnessSubsystems
public import EntropyFluctuation.TensorIndex

@[expose] public section

/-! Exact finite-sum naturality and composition of actual subsystem
reductions and embeddings. These lemmas carry the canonical tensor index
coherences into matrices, before any entropy inequality is applied. -/
namespace EntropyFluctuation.TensorSubsystems
open Matrix Finset EntropyGradient
open scoped Classical Kronecker
noncomputable section

variable {n a b c d : Type*}

/-- Reindexing local and complementary bases reindexes only the retained
marginal; the environment relabeling disappears in the finite sum. -/
theorem reduce_change_factors [Fintype b] [Fintype d] (e : n ≃ a × b) (f : a ≃ c) (g : b ≃ d)
    (ρ : Matrix n n ℂ) :
    reduce (e.trans (Equiv.prodCongr f g)) ρ = (reduce e ρ).submatrix f.symm f.symm := by
  ext i j
  change (∑ k : d, ρ (e.symm (f.symm i, g.symm k))
    (e.symm (f.symm j, g.symm k))) =
      ∑ k : b, ρ (e.symm (f.symm i, k)) (e.symm (f.symm j, k))
  exact g.symm.sum_comp (fun k => ρ (e.symm (f.symm i,k)) (e.symm (f.symm j,k)))

/-- Observable embeddings transform contravariantly in the retained basis
and are unchanged by a relabeling of complementary coordinates. -/
theorem embed_change_factors [DecidableEq b] [DecidableEq d] (e : n ≃ a × b) (f : a ≃ c) (g : b ≃ d)
    (M : Matrix c c ℂ) :
    embed (e.trans (Equiv.prodCongr f g)) M = embed e (M.submatrix f f) := by
  ext i j
  simp [embed, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Nested tensor factorization with all complement coordinates retained. -/
def composeFactor (e : n ≃ a × b) (f : a ≃ c × d) : n ≃ c × d × b :=
  (e.trans (Equiv.prodCongr f (Equiv.refl b))).trans (Equiv.prodAssoc c d b)

/-- Actual partial traces compose by an exact double-sum identity. -/
theorem reduce_compose [Fintype b] [Fintype d] (e : n ≃ a × b) (f : a ≃ c × d) (ρ : Matrix n n ℂ) :
    reduce f (reduce e ρ) = reduce (composeFactor e f) ρ := by
  ext i j
  change (∑ l : d, ∑ k : b,
      ρ (e.symm (f.symm (i,l),k)) (e.symm (f.symm (j,l),k))) =
    ∑ lk : d × b, ρ (e.symm (f.symm (i,lk.1),lk.2))
      (e.symm (f.symm (j,lk.1),lk.2))
  rw [Fintype.sum_prod_type]

/-- Nested actual observable embeddings compose in the reverse direction. -/
theorem embed_compose [DecidableEq b] [DecidableEq d] (e : n ≃ a × b) (f : a ≃ c × d) (M : Matrix c c ℂ) :
    embed e (embed f M) = embed (composeFactor e f) M := by
  ext i j
  simp only [embed, composeFactor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

section Reindex
variable {m : Type*}

/-- Relabeling the ambient basis and then tracing is the same actual map as
composing the factorization with that relabeling. -/
theorem reduce_reindex [Fintype b] (u : m ≃ n) (e : m ≃ a × b) (ρ : Matrix n n ℂ) :
    reduce e (ρ.submatrix u u) = reduce (u.symm.trans e) ρ := by
  rfl

/-- The matching identity for embedding subsystem observables. -/
theorem embed_reindex [DecidableEq b] (u : m ≃ n) (e : n ≃ a × b) (M : Matrix a a ℂ) :
    (embed e M).submatrix u u = embed (u.trans e) M := by
  rfl

end Reindex
end
end EntropyFluctuation.TensorSubsystems

end -- Palomar public export section
