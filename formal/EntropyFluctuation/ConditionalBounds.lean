module

public import EntropyFluctuation.ConditionalDefinitions
public import EntropyFluctuation.MatrixSpectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

@[expose] public section

/-! The factor-two conditional-information endpoint, for actual marginals.
All dimension factors cancel before the scalar comparison is applied. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {dA dB dC : ℕ} [NeZero dA] [NeZero dC]

/-- A faithful state sandwich controls the conditional reference logarithm.
No bound on a noncommuting log difference is inserted as an assumption. -/
theorem conditionalLog_lower {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (MatABC dA dB dC) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (MatABC dA dB dC) M) :
    algebraMap ℝ (MatABC dA dB dC) (2 * Real.log m - Real.log M) ≤
      conditionalLog ρ := by
  have hdA : 0 < (dA : ℝ) := by exact_mod_cast NeZero.pos dA
  have hdC : 0 < (dC : ℝ) := by exact_mod_cast NeZero.pos dC
  have hab := marginalAB_mono hlower
  have hbc := marginalBC_mono hlower
  have hb := marginalB_mono hupper
  rw [marginalAB_algebraMap] at hab
  rw [marginalBC_algebraMap] at hbc
  rw [marginalB_algebraMap] at hb
  have hablog := liftAB_mono (dC := dC)
    (CFC.log_le_log hab (isStrictlyPositive_algebraMap (mul_pos hdC hm)))
  have hbclog := liftBC_mono (dA := dA)
    (CFC.log_le_log hbc (isStrictlyPositive_algebraMap (mul_pos hdA hm)))
  have hblog := liftB_mono (dA := dA) (dC := dC)
    (CFC.log_le_log hb (marginalB_posDef hρ).isStrictlyPositive)
  rw [CFC.log_algebraMap, liftAB_algebraMap] at hablog
  rw [CFC.log_algebraMap, liftBC_algebraMap] at hbclog
  rw [CFC.log_algebraMap, liftB_algebraMap] at hblog
  have hs := sub_le_sub (add_le_add hablog hbclog) hblog
  rw [← map_add, ← map_sub] at hs
  have hid : Real.log ((dC : ℝ) * m) + Real.log ((dA : ℝ) * m) -
      Real.log ((dA : ℝ) * (dC : ℝ) * M) = 2 * Real.log m - Real.log M := by
    rw [Real.log_mul hdC.ne' hm.ne', Real.log_mul hdA.ne' hm.ne',
      Real.log_mul (mul_pos hdA hdC).ne' hM.ne', Real.log_mul hdA.ne' hdC.ne']
    ring
  rw [hid] at hs
  exact hs

/-- The actual two-basis conditional information spectrum is at most twice
its global log condition width. -/
theorem conditional_spectral_upper {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (MatABC dA dB dC) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (MatABC dA dB dC) M) :
    ∀ i j,
      (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian).eigenvalues i -
      (conditionalLog_hermitian ρ).eigenvalues j ≤ 2 * (Real.log M - Real.log m) := by
  have hlogupper := CFC.log_le_log hupper hρ.isStrictlyPositive
  rw [CFC.log_algebraMap] at hlogupper
  have hs := Quantum.spectral_upper_of_order
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian)
    (conditionalLog_hermitian ρ) (Real.log M) (2 * Real.log m - Real.log M)
    hlogupper (conditionalLog_lower hρ hm hM hlower hupper)
  intro i j
  have hij := hs i j
  linarith

/-- Conditional relative information operator, with all marginal logarithms
embedded on the actual tripartite matrix space. -/
def informationOperator (ρ : MatABC dA dB dC) : MatABC dA dB dC :=
  CFC.log ρ - conditionalLog ρ

def conditionalInformation (ρ : MatABC dA dB dC) : ℝ :=
  (ρ * informationOperator ρ).trace.re

def conditionalSecondMoment (ρ : MatABC dA dB dC) : ℝ :=
  (ρ * informationOperator ρ ^ 2).trace.re

def conditionalVariance (ρ : MatABC dA dB dC) : ℝ :=
  conditionalSecondMoment ρ - conditionalInformation ρ ^ 2

/-- Stronger second-moment bound retaining the mass of the actual reference.
The reference-mass theorem is used only in the public final wrapper. -/
theorem conditional_second_moment_with_mass {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (MatABC dA dB dC) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (MatABC dA dB dC) M) :
    conditionalSecondMoment ρ ≤ Scalar.coefficient (2 * (Real.log M - Real.log m)) *
      (conditionalInformation ρ + (conditionalReference ρ).trace.re - 1) := by
  have he : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hρ.isStrictlyPositive
  have ht : (NormedSpace.exp (CFC.log ρ)).trace.re = 1 := by rw [he, htrace]; rfl
  have hs := Quantum.spectral_second_moment_with_mass
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian)
    (conditionalLog_hermitian ρ) (2 * (Real.log M - Real.log m)) ht
    (conditional_spectral_upper hρ hm hM hlower hupper)
  simpa only [Quantum.mean, he, conditionalSecondMoment, conditionalInformation,
    informationOperator, conditionalReference] using hs

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
