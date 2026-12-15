module

public import EntropyFluctuation.SubsystemGeometry
public import EntropyFluctuation.ReindexGeometry
public import EntropyFluctuation.TensorSubsystems

@[expose] public section

/-! Concrete centered subsystem observables and their functorial tensor
identities. These are exact matrix identities used to assemble all cuts of
one state into one common Hilbert--Schmidt information-vector family. -/
namespace EntropyFluctuation.TensorSubsystems
open Matrix Finset EntropyGradient
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section

variable {n a b c d : Type*}
variable [Fintype n] [Fintype a] [Fintype b] [Fintype c] [Fintype d]
variable [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]

/-- The actual centered information observable of a subsystem, embedded in
the ambient matrix algebra. -/
def observable (e : n ≃ a × b) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  embed e (Quantum.centeredSelfInformation (reduce e ρ)
    (-(reduce e ρ * CFC.log (reduce e ρ)).trace.re))

/-- The concrete information vector is the observable acting on sqrtρ. -/
theorem informationVector_eq (e : n ≃ a × b) (ρ : Matrix n n ℂ) :
    subsystemInformationVector e ρ = Quantum.hsVector (observable e ρ * CFC.sqrt ρ) := rfl

omit [Fintype n] [DecidableEq n] in
/-- The embedded information observable is Hermitian. -/
theorem observable_hermitian (e : n ≃ a × b) (ρ : Matrix n n ℂ) :
    (observable e ρ).IsHermitian := embed_hermitian e (Quantum.centeredSelfInformation_hermitian _ _)

omit [Fintype n] [DecidableEq n] in
/-- The actual centered observable is independent of basis labels on either
side of a tensor factorization. -/
theorem observable_change_factors (e : n ≃ a × b) (f : a ≃ c) (g : b ≃ d)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    observable (e.trans (f.prodCongr g)) ρ = observable e ρ := by
  unfold observable
  rw [reduce_change_factors, Quantum.entropy_reindex f.symm (reduce_hermitian e hρ),
    Quantum.centeredSelfInformation_reindex f.symm (reduce_hermitian e hρ),
    embed_change_factors]
  congr 1
  ext i j
  simp

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] in
/-- Nested subsystem centering is performed in the actual iterated marginal. -/
theorem observable_compose (e : n ≃ a × b) (f : a ≃ c × d) (ρ : Matrix n n ℂ) :
    observable (composeFactor e f) ρ = embed e (observable f (reduce e ρ)) := by
  unfold observable
  rw [← reduce_compose]
  exact (embed_compose e f _).symm

omit [Fintype n] [DecidableEq n] [DecidableEq b] [DecidableEq d] in
/-- The actual entropy is independent of local and complementary basis labels. -/
theorem entropy_change_factors (e : n ≃ a × b) (f : a ≃ c) (g : b ≃ d)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    -(reduce (e.trans (f.prodCongr g)) ρ * CFC.log (reduce (e.trans (f.prodCongr g)) ρ)).trace.re =
      -(reduce e ρ * CFC.log (reduce e ρ)).trace.re := by
  rw [reduce_change_factors]
  exact Quantum.entropy_reindex f.symm (reduce_hermitian e hρ)

/-- Four-observable information defects preserve their full norm when they
are embedded in a larger actual state. -/
theorem embedded_four_norm (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (A B C D : Matrix a a ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) (hD : D.IsHermitian) :
    ‖Quantum.hsVector (embed e A * CFC.sqrt ρ) + Quantum.hsVector (embed e B * CFC.sqrt ρ) -
      Quantum.hsVector (embed e C * CFC.sqrt ρ) - Quantum.hsVector (embed e D * CFC.sqrt ρ)‖ =
    ‖Quantum.hsVector (A * CFC.sqrt (reduce e ρ)) + Quantum.hsVector (B * CFC.sqrt (reduce e ρ)) -
      Quantum.hsVector (C * CFC.sqrt (reduce e ρ)) - Quantum.hsVector (D * CFC.sqrt (reduce e ρ))‖ := by
  have hadd (X Y : Matrix a a ℂ) : embed e (X+Y) = embed e X + embed e Y := by
    rw [← sub_neg_eq_add, embed_sub, embed_neg, sub_neg_eq_add]
  have he (X Y Z W : Matrix n n ℂ) :
      Quantum.hsVector (X * CFC.sqrt ρ) + Quantum.hsVector (Y * CFC.sqrt ρ) -
        Quantum.hsVector (Z * CFC.sqrt ρ) - Quantum.hsVector (W * CFC.sqrt ρ) =
      Quantum.hsVector ((X+Y-Z-W) * CFC.sqrt ρ) := by
    rw [sub_mul, sub_mul, add_mul, Quantum.hsVector_sub, Quantum.hsVector_sub, Quantum.hsVector_add]
  rw [he, ← hadd, ← embed_sub, ← embed_sub]
  rw [subsystem_action_norm e hρ (((hA.add hB).sub hC).sub hD)]
  rw [sub_mul, sub_mul, add_mul, Quantum.hsVector_sub, Quantum.hsVector_sub, Quantum.hsVector_add]

end
end EntropyFluctuation.TensorSubsystems

end -- Palomar public export section
