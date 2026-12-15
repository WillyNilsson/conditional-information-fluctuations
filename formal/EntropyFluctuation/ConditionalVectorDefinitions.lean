module

public import EntropyFluctuation.ConditionalBounds
public import EntropyFluctuation.ConditionalTracePairing
public import EntropyFluctuation.HilbertSchmidt

@[expose] public section

/-! Actual centered modular vectors and the entropy-deficit stability bound. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

/-- Von Neumann entropy in its trace-log form. -/
def entropy {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(ρ * CFC.log ρ).trace.re

variable {dA dB dC : ℕ}

theorem conditionalInformation_eq_entropies (ρ : MatABC dA dB dC) :
    conditionalInformation ρ = entropy (marginalAB ρ) + entropy (marginalBC ρ) -
      entropy (marginalB ρ) - entropy ρ := by
  simp only [conditionalInformation, informationOperator, conditionalLog, Matrix.mul_sub,
    Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re]
  rw [trace_mul_liftAB, trace_mul_liftBC, trace_mul_liftB]
  unfold entropy
  ring

/-- Centered information vector for a particular Hermitian observable. -/
def centeredVector (ρ L : MatABC dA dB dC) (H : ℝ) :
    EuclideanSpace ℂ (ABC dA dB dC × ABC dA dB dC) :=
  Quantum.hsVector ((-L - H • (1 : MatABC dA dB dC)) * CFC.sqrt ρ)

def vectorABC (ρ : MatABC dA dB dC) := centeredVector ρ (CFC.log ρ) (entropy ρ)
def vectorAB (ρ : MatABC dA dB dC) :=
  centeredVector ρ (liftAB (CFC.log (marginalAB ρ))) (entropy (marginalAB ρ))
def vectorBC (ρ : MatABC dA dB dC) :=
  centeredVector ρ (liftBC (CFC.log (marginalBC ρ))) (entropy (marginalBC ρ))
def vectorB (ρ : MatABC dA dB dC) :=
  centeredVector ρ (liftB (CFC.log (marginalB ρ))) (entropy (marginalB ρ))

/-- The entropy valuation defect is precisely the centered conditional
information operator applied to the square-root state. -/
theorem conditional_vector_defect (ρ : MatABC dA dB dC) :
    vectorAB ρ + vectorBC ρ - vectorB ρ - vectorABC ρ =
      Quantum.hsVector ((informationOperator ρ - conditionalInformation ρ •
        (1 : MatABC dA dB dC)) * CFC.sqrt ρ) := by
  unfold vectorAB vectorBC vectorB vectorABC centeredVector
  rw [← Quantum.hsVector_add, ← Quantum.hsVector_sub, ← Quantum.hsVector_sub]
  congr 1
  rw [conditionalInformation_eq_entropies]
  simp only [informationOperator, conditionalLog, sub_smul, add_smul,
    neg_mul, sub_mul, add_mul, Matrix.smul_mul]
  abel


end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
