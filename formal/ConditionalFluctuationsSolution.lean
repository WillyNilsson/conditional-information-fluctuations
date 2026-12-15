module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import EntropyFluctuation.ConditionalInformation
public import EntropyFluctuation.SharpnessQuantum

/-! A directly readable tripartite matrix statement. Logarithms are natural.
The marginals below are actual entrywise partial traces; no marginal or
exponential-reference inequality is an assumption of any selected theorem. -/

@[expose] public noncomputable section
namespace ConditionalFluctuations
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

abbrev Index (dA dB dC : ℕ) := Fin dA × Fin dB × Fin dC
abbrev StateMatrix (dA dB dC : ℕ) := Matrix (Index dA dB dC) (Index dA dB dC) ℂ

variable {dA dB dC : ℕ}

def partialTraceAB (ρ : StateMatrix dA dB dC) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  fun ab₁ ab₂ => ∑ c : Fin dC, ρ (ab₁.1, ab₁.2, c) (ab₂.1, ab₂.2, c)

def partialTraceBC (ρ : StateMatrix dA dB dC) :
    Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ :=
  fun bc₁ bc₂ => ∑ a : Fin dA, ρ (a, bc₁) (a, bc₂)

def partialTraceB (ρ : StateMatrix dA dB dC) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun b₁ b₂ => ∑ a : Fin dA, ∑ c : Fin dC, ρ (a, b₁, c) (a, b₂, c)

def liftAB (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    StateMatrix dA dB dC :=
  (M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ)).submatrix
    (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)).symm
    (Equiv.prodAssoc (Fin dA) (Fin dB) (Fin dC)).symm

def liftBC (M : Matrix (Fin dB × Fin dC) (Fin dB × Fin dC) ℂ) :
    StateMatrix dA dB dC :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ M

def liftB (M : Matrix (Fin dB) (Fin dB) ℂ) : StateMatrix dA dB dC :=
  (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ
    (M ⊗ₖ (1 : Matrix (Fin dC) (Fin dC) ℂ))

/-- log ρ − log ρ_AB − log ρ_BC + log ρ_B, on the original ABC space. -/
def informationOperator (ρ : StateMatrix dA dB dC) : StateMatrix dA dB dC :=
  CFC.log ρ - (liftAB (CFC.log (partialTraceAB ρ)) +
    liftBC (CFC.log (partialTraceBC ρ)) - liftB (CFC.log (partialTraceB ρ)))

def information (ρ : StateMatrix dA dB dC) : ℝ :=
  (ρ * informationOperator ρ).trace.re

def secondMoment (ρ : StateMatrix dA dB dC) : ℝ :=
  (ρ * informationOperator ρ ^ 2).trace.re

/-- The ordinary centered quantum variance, not an assumed scalar surrogate. -/
def variance (ρ : StateMatrix dA dB dC) : ℝ :=
  (ρ * (informationOperator ρ - information ρ • (1 : StateMatrix dA dB dC))^2).trace.re

/-- Exact log(λ_max/λ_min), using the matrix's genuine extreme eigenvalues. -/
def spectralWidth [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) : ℝ :=
  Real.log ((Finset.univ.sup' Finset.univ_nonempty hρ.isHermitian.eigenvalues) /
    (Finset.univ.inf' Finset.univ_nonempty hρ.isHermitian.eigenvalues))

/-- Continuous sharp coefficient, including the zero endpoint. -/
def coefficient (M : ℝ) : ℝ :=
  if M = 0 then 2 else M^2 / (Real.exp (-M) - 1 + M)

/-! Explicit bridges to the preserved mathematical development. -/

theorem informationOperator_eq_source (ρ : StateMatrix dA dB dC) :
    informationOperator ρ =
      EntropyFluctuation.ConditionalTraceMass.informationOperator ρ := rfl

theorem information_eq_source (ρ : StateMatrix dA dB dC) :
    information ρ = EntropyFluctuation.ConditionalTraceMass.conditionalInformation ρ := rfl

theorem secondMoment_eq_source (ρ : StateMatrix dA dB dC) :
    secondMoment ρ = EntropyFluctuation.ConditionalTraceMass.conditionalSecondMoment ρ := rfl

theorem spectralWidth_eq_source [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) :
    spectralWidth hρ = EntropyFluctuation.Quantum.logConditionWidth hρ := rfl

theorem coefficient_eq_source (M : ℝ) :
    coefficient M = EntropyFluctuation.Scalar.coefficient M := by
  by_cases h : M = 0
  · subst M
    simp only [coefficient, ite_eq_left rfl, EntropyFluctuation.Scalar.coefficient_zero]
  · rw [coefficient, ite_eq_right h, EntropyFluctuation.Scalar.coefficient_formula M h]

theorem variance_eq_source {ρ : StateMatrix dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    variance ρ = EntropyFluctuation.ConditionalTraceMass.conditionalVariance ρ :=
  (EntropyFluctuation.ConditionalTraceMass.conditionalVariance_eq_centered_trace hρ htrace).symm

theorem second_moment_bound {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    secondMoment ρ ≤ coefficient (2 * spectralWidth hρ) * information ρ := by
  simpa only [secondMoment_eq_source, coefficient_eq_source, spectralWidth_eq_source,
    information_eq_source] using
    EntropyFluctuation.ConditionalTraceMass.conditional_second_moment_spectral hρ htrace

theorem variance_bound {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    variance ρ ≤ coefficient (2 * spectralWidth hρ) * information ρ - information ρ^2 := by
  rw [variance_eq_source hρ htrace, coefficient_eq_source, spectralWidth_eq_source,
    information_eq_source]
  exact EntropyFluctuation.ConditionalTraceMass.conditional_variance_spectral hρ htrace

theorem variance_identity {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    variance ρ = secondMoment ρ - information ρ^2 := by
  rw [variance_eq_source hρ htrace, secondMoment_eq_source, information_eq_source]
  rfl

theorem zero_width {dA dB dC : ℕ} [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : StateMatrix dA dB dC} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    (hwidth : spectralWidth hρ = 0) :
    information ρ = 0 ∧ secondMoment ρ = 0 ∧ variance ρ = 0 := by
  rw [information_eq_source, secondMoment_eq_source, variance_eq_source hρ htrace]
  exact EntropyFluctuation.ConditionalTraceMass.conditional_zero_width hρ htrace hwidth

theorem second_moment_sharp (b c : ℝ) (hb : 0 < b) (hc : c < coefficient (2*b)) :
    ∃ k : ℕ, ∃ ρ : StateMatrix (k+1) 1 (k+1), ∃ hρ : ρ.PosDef,
      ρ.trace = 1 ∧ spectralWidth hρ = b ∧ c * information ρ < secondMoment ρ := by
  rw [coefficient_eq_source] at hc
  obtain ⟨k, ρ, hρ, htrace, hwidth, hfail⟩ :=
    EntropyFluctuation.Sharpness.exists_quantum_secondMoment_violation b c hb hc
  exact ⟨k, ρ, hρ, htrace, hwidth, hfail⟩

theorem variance_sharp (b c : ℝ) (hb : 0 < b) (hc : c < coefficient (2*b)) :
    ∃ k : ℕ, ∃ ρ : StateMatrix (k+1) 1 (k+1), ∃ hρ : ρ.PosDef,
      ρ.trace = 1 ∧ spectralWidth hρ = b ∧ c * information ρ < variance ρ := by
  rw [coefficient_eq_source] at hc
  obtain ⟨k, ρ, hρ, htrace, hwidth, hfail⟩ :=
    EntropyFluctuation.Sharpness.exists_quantum_variance_violation b c hb hc
  refine ⟨k, ρ, hρ, htrace, hwidth, ?_⟩
  rw [information_eq_source, variance_eq_source hρ htrace]
  exact hfail

end ConditionalFluctuations
end
