module

public import EntropyFluctuation.MatrixSpectrum
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-! Concrete extreme eigenvalues and the exact logarithmic condition number.
The state-level theorem can therefore choose its spectral bounds internally. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

def leastEigenvalue {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) : ℝ :=
  univ.inf' univ_nonempty hρ.isHermitian.eigenvalues

def greatestEigenvalue {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) : ℝ :=
  univ.sup' univ_nonempty hρ.isHermitian.eigenvalues

def logConditionWidth {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) : ℝ :=
  Real.log (greatestEigenvalue hρ / leastEigenvalue hρ)

theorem leastEigenvalue_pos {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    0 < leastEigenvalue hρ := by
  apply (Finset.lt_inf'_iff univ_nonempty).mpr
  intro i _
  exact hρ.isStrictlyPositive.spectrum_pos (hρ.isHermitian.eigenvalues_mem_spectrum_real i)

theorem leastEigenvalue_le {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (i : n) :
    leastEigenvalue hρ ≤ hρ.isHermitian.eigenvalues i :=
  Finset.inf'_le _ (mem_univ i)

theorem le_greatestEigenvalue {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (i : n) :
    hρ.isHermitian.eigenvalues i ≤ greatestEigenvalue hρ :=
  Finset.le_sup' _ (mem_univ i)

theorem leastEigenvalue_le_greatest {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    leastEigenvalue hρ ≤ greatestEigenvalue hρ := by
  let i : n := Classical.choice inferInstance
  exact (leastEigenvalue_le hρ i).trans (le_greatestEigenvalue hρ i)

theorem greatestEigenvalue_pos {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    0 < greatestEigenvalue hρ := (leastEigenvalue_pos hρ).trans_le
      (leastEigenvalue_le_greatest hρ)

theorem leastEigenvalue_algebraMap_le {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    algebraMap ℝ (Matrix n n ℂ) (leastEigenvalue hρ) ≤ ρ := by
  apply (algebraMap_le_iff_le_spectrum hρ.isHermitian.isSelfAdjoint).mpr
  intro x hx
  obtain ⟨i, rfl⟩ := hρ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
  exact leastEigenvalue_le hρ i

theorem le_greatestEigenvalue_algebraMap {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    ρ ≤ algebraMap ℝ (Matrix n n ℂ) (greatestEigenvalue hρ) := by
  apply (le_algebraMap_iff_spectrum_le hρ.isHermitian.isSelfAdjoint).mpr
  intro x hx
  obtain ⟨i, rfl⟩ := hρ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
  exact le_greatestEigenvalue hρ i

theorem logConditionWidth_eq {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    logConditionWidth hρ = Real.log (greatestEigenvalue hρ) - Real.log (leastEigenvalue hρ) :=
  Real.log_div (greatestEigenvalue_pos hρ).ne' (leastEigenvalue_pos hρ).ne'

theorem logConditionWidth_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    0 ≤ logConditionWidth hρ := by
  apply Real.log_nonneg
  exact (one_le_div (leastEigenvalue_pos hρ)).mpr (leastEigenvalue_le_greatest hρ)

end
end EntropyFluctuation.Quantum

end -- Palomar public export section
