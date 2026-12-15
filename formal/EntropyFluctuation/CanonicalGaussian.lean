module

public import EntropyFluctuation.CanonicalNetwork
public import EntropyFluctuation.GaussianCoupling

@[expose] public section

/-! The minimum-event Gaussian comparison instantiated with the actual
information vectors of a finite tensor-product density matrix. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems LatticeStability
open GaussianCoupling MeasureTheory ProbabilityTheory
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]
variable [∀ i, Nonempty (D i)]
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

/-- The paper's shifted minimum survival comparison, with the concrete
standard Gaussian coupling of actual physical cut information vectors. -/
theorem physical_gaussian_minimum_comparison (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hgap : ∀ x y, latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) ≤ ε)
    (α r : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    let E := EuclideanSpace ℂ ((∀ i, D i) × (∀ i, D i))
    let f := latticeVector D cuts ρ
    let σ := ((Fintype.card (Irreducibles L)-1 : ℕ) : ℝ) *
      Real.sqrt (Scalar.coefficient (2*Quantum.logConditionWidth hρ)*ε)
    (stdGaussian E).real
        (minimumEvent (latticeModel f) (r + threshold (Fintype.card L) σ α)) - α ≤
      (stdGaussian E).real (minimumEvent f r) ∧
    (stdGaussian E).real (minimumEvent f r) ≤
      (stdGaussian E).real
        (minimumEvent (latticeModel f) (r - threshold (Fintype.card L) σ α)) + α :=
  lattice_minimum_comparison _ _ α r
    (lattice_norm_defect D cuts hρ htrace ε hε hgap) hα hα1

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
