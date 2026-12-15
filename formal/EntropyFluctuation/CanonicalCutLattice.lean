module

public import EntropyFluctuation.CanonicalCutGeometry

@[expose] public section

/-! Restricting the canonical physical field to a finite distributive cut
family. A lattice homomorphism states only the combinatorics of the family;
all physical consistency and norm/entropy inequalities have been proved. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]
variable {L : Type*} [DistribLattice L]

/-- The actual entropy field on a distributive family of physical cuts. -/
def latticeEntropy (cuts : LatticeHom L (Finset Sites))
    (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (x : L) : ℝ :=
  cutEntropy D ρ (fun i => i ∈ cuts x)

/-- The actual information-vector field on that same cut family. -/
def latticeVector (cuts : LatticeHom L (Finset Sites))
    (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (x : L) :
    EuclideanSpace ℂ ((∀ i, D i) × (∀ i, D i)) :=
  cutVector D ρ (fun i => i ∈ cuts x)

/-- The canonical pairwise deficit is the lattice entropy deficit. -/
theorem lattice_deficit_eq (cuts : LatticeHom L (Finset Sites))
    (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (x y : L) :
    cutDeficit D ρ (fun i => i ∈ cuts x) (fun i => i ∈ cuts y) =
      latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
        latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) := by
  simp only [cutDeficit, latticeEntropy, map_inf, map_sup, Finset.inf_eq_inter, Finset.sup_eq_union, Finset.mem_inter, Finset.mem_union]

/-- The canonical pairwise vector is the lattice modular vector. -/
theorem lattice_vector_defect_eq (cuts : LatticeHom L (Finset Sites))
    (ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ) (x y : L) :
    cutVector D ρ (fun i => i ∈ cuts x) + cutVector D ρ (fun i => i ∈ cuts y) -
      cutVector D ρ (fun i => i ∈ cuts x ∧ i ∈ cuts y) -
      cutVector D ρ (fun i => i ∈ cuts x ∨ i ∈ cuts y) =
    latticeVector D cuts ρ x + latticeVector D cuts ρ y -
      latticeVector D cuts ρ (x ⊓ y) - latticeVector D cuts ρ (x ⊔ y) := by
  simp only [latticeVector, map_inf, map_sup, Finset.inf_eq_inter, Finset.sup_eq_union, Finset.mem_inter, Finset.mem_union]

/-- Nested covariances of the actual cut-lattice field are real. -/
theorem lattice_nested_real (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosSemidef)
    (x y : L) (hxy : x ≤ y ∨ y ≤ x) :
    (inner ℂ (latticeVector D cuts ρ x) (latticeVector D cuts ρ y)).im = 0 := by
  rcases hxy with hxy | hyx
  · exact nested_covariance_real D _ _ (fun i hi => OrderHomClass.mono cuts hxy hi) hρ
  · have h := nested_covariance_real D (fun i => i ∈ cuts y) (fun i => i ∈ cuts x)
      (fun i hi => OrderHomClass.mono cuts hyx hi) hρ
    have hs : (inner ℂ (latticeVector D cuts ρ x) (latticeVector D cuts ρ y)).im =
        -(inner ℂ (latticeVector D cuts ρ y) (latticeVector D cuts ρ x)).im :=
      inner_im_symm (𝕜 := ℂ) _ _
    rw [hs]
    exact neg_eq_zero.mpr h

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
