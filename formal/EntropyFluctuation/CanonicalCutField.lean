module

public import EntropyFluctuation.CanonicalCutLattice
public import EntropyFluctuation.CanonicalCutStability

@[expose] public section

/-! The proved quantum entropy and norm-defect inequalities for an actual
canonical cut-lattice field. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]
variable {L : Type*} [DistribLattice L]
variable [∀ i, Nonempty (D i)]

/-- Submodularity is derived for the actual entropy field. -/
theorem lattice_entropy_submodular (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (x y : L) :
    0 ≤ latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) := by
  rw [← lattice_deficit_eq]
  exact cut_deficit_nonneg D _ _ hρ htrace

/-- The physical entropy defect controls the full common-Hilbert-space
vector defect for every pair in the cut lattice. -/
theorem lattice_squared_defect (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (x y : L) :
    ‖latticeVector D cuts ρ x + latticeVector D cuts ρ y -
      latticeVector D cuts ρ (x ⊓ y) - latticeVector D cuts ρ (x ⊔ y)‖^2 ≤
      Scalar.coefficient (2*Quantum.logConditionWidth hρ) *
        (latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
          latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y)) := by
  have h := cut_condition_stability D (fun i => i ∈ cuts x) (fun i => i ∈ cuts y) hρ htrace
  rw [lattice_vector_defect_eq, lattice_deficit_eq] at h
  exact h.trans (sub_le_self _ (sq_nonneg _))

/-- A numerical entropy-deficit upper bound gives a proved uniform norm
bound for the actual canonical field. -/
theorem lattice_norm_defect (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hgap : ∀ x y, latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) ≤ ε)
    (x y : L) :
    ‖latticeVector D cuts ρ x + latticeVector D cuts ρ y -
      latticeVector D cuts ρ (x ⊓ y) - latticeVector D cuts ρ (x ⊔ y)‖ ≤
      Real.sqrt (Scalar.coefficient (2*Quantum.logConditionWidth hρ)*ε) := by
  have hc := (Scalar.coefficient_positive (2*Quantum.logConditionWidth hρ)).le
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg hc hε)]
  exact (lattice_squared_defect D cuts hρ htrace x y).trans
    (mul_le_mul_of_nonneg_left (hgap x y) hc)

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
