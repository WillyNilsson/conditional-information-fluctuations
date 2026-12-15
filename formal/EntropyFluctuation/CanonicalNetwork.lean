module

public import EntropyFluctuation.CanonicalCutField
public import EntropyFluctuation.ImaginaryCovariance

@[expose] public section

/-! End-to-end physical cut-lattice rigidity. The vectors and entropies are
constructed from one density matrix on an actual finite product basis, and
the spectral covariance tail is the actual Gram eigenvalue tail.

The density matrix rho in this module is the faithful top marginal: Sites
ranges over the sites in the lattice's top cut. A larger ambient state can
be merely positive semidefinite. The exact subsystem-action covariance and
norm isometries transport these statements to such an ambient state,
including a purification, without imposing ambient faithfulness. -/
namespace EntropyFluctuation.CanonicalCuts
open Matrix Finset EntropyGradient TensorIndex TensorSubsystems LatticeStability CovarianceTail
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {Sites : Type*} [Fintype Sites] (D : Sites → Type*) [∀ i, Fintype (D i)]
variable [∀ i, Nonempty (D i)]
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

/-- The nonuniform entropy certificate and pointwise reconstruction bound
for actual physical cut vectors, with every hypothesis derived from rho. -/
theorem physical_nonuniform_certificate (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (x : L) :
    0 ≤ latticeModel (latticeEntropy D cuts ρ) x - latticeEntropy D cuts ρ x ∧
      ‖latticeVector D cuts ρ x - latticeModel (latticeVector D cuts ρ) x‖^2 ≤
      ((irreducibleCard x - 1 : ℕ) : ℝ) * Scalar.coefficient (2*Quantum.logConditionWidth hρ) *
        (latticeModel (latticeEntropy D cuts ρ) x - latticeEntropy D cuts ρ x) :=
  finite_distributive_nonuniform _ _ _ (Scalar.coefficient_positive _).le
    (lattice_entropy_submodular D cuts hρ htrace) (lattice_squared_defect D cuts hρ htrace) x

/-- The nonuniform physical certificate bounds the actual covariance
spectrum beyond one real coordinate per join irreducible plus a baseline. -/
theorem physical_nonuniform_covariance_tail (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    covarianceTail (latticeVector D cuts ρ) (Fintype.card (Irreducibles L)+1) ≤
      Scalar.coefficient (2*Quantum.logConditionWidth hρ) * ∑ x : L,
        ((irreducibleCard x - 1 : ℕ) : ℝ) *
          (latticeModel (latticeEntropy D cuts ρ) x - latticeEntropy D cuts ρ x) :=
  finite_distributive_covariance_nonuniform _ _ _ (Scalar.coefficient_positive _).le
    (lattice_entropy_submodular D cuts hρ htrace) (lattice_squared_defect D cuts hρ htrace)

/-- The physical uniform covariance-tail theorem with helper-count rank.
The helper embedding records only the combinatorics of the closed cut family. -/
theorem physical_covariance_tail {Helpers : Type*} [Fintype Helpers]
    (helperCuts : LatticeHom L (Finset Helpers)) (hinj : Function.Injective helperCuts)
    (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (ε : ℝ)
    (hgap : ∀ x y, latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) ≤ ε) :
    covarianceTail (latticeVector D cuts ρ) (Fintype.card Helpers+1) ≤
      (Scalar.coefficient (2*Quantum.logConditionWidth hρ)*ε) *
        ∑ x : L, (((irreducibleCard x - 1 : ℕ) : ℝ)^2) := by
  apply cut_lattice_covariance_tail_of_squared_defect helperCuts hinj
  intro x y
  exact (lattice_squared_defect D cuts hρ htrace x y).trans
    (mul_le_mul_of_nonneg_left (hgap x y) (Scalar.coefficient_positive _).le)

/-- All actual cut vectors are simultaneously approximated in one real
subspace of dimension at most the helper count plus one. -/
theorem physical_low_rank_approximation {Helpers : Type*} [Fintype Helpers]
    (helperCuts : LatticeHom L (Finset Helpers)) (hinj : Function.Injective helperCuts)
    (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hgap : ∀ x y, latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) ≤ ε) :
    ∃ S : Submodule ℝ (EuclideanSpace ℂ ((∀ i, D i) × (∀ i, D i))),
      FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ Fintype.card Helpers+1 ∧
      ∀ x : L, ∃ y ∈ S, ‖latticeVector D cuts ρ x - y‖ ≤
        ((irreducibleCard x - 1 : ℕ) : ℝ) *
          Real.sqrt (Scalar.coefficient (2*Quantum.logConditionWidth hρ)*ε) :=
  cut_lattice_approximation helperCuts hinj _ _ (lattice_norm_defect D cuts hρ htrace ε hε hgap)

omit [OrderBot L] [Fintype L] in
/-- The actual imaginary covariance is bounded by the global spectral
width times the entropy-controlled modular error. -/
theorem physical_imaginary_covariance (cuts : LatticeHom L (Finset Sites))
    {ρ : Matrix (∀ i, D i) (∀ i, D i) ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hgap : ∀ x y, latticeEntropy D cuts ρ x + latticeEntropy D cuts ρ y -
      latticeEntropy D cuts ρ (x ⊓ y) - latticeEntropy D cuts ρ (x ⊔ y) ≤ ε)
    (x y : L) :
    |(inner ℂ (latticeVector D cuts ρ x) (latticeVector D cuts ρ y)).im| ≤
      Quantum.logConditionWidth hρ / 2 *
        Real.sqrt (Scalar.coefficient (2*Quantum.logConditionWidth hρ)*ε) := by
  apply ImaginaryCovariance.imaginary_covariance_width_bound
    (latticeVector D cuts ρ) _ _ (lattice_nested_real D cuts hρ.posSemidef)
    (lattice_norm_defect D cuts hρ htrace ε hε hgap)
  intro x
  exact cut_vector_norm_le D _ hρ htrace

end
end EntropyFluctuation.CanonicalCuts

end -- Palomar public export section
