module

public import EntropyFluctuation.TripleGeometry
public import EntropyFluctuation.ConditionalVectors

@[expose] public section

/-! Conditional modular stability for any finite tripartite basis. -/
namespace EntropyFluctuation.EntropyGradient
open Matrix Finset ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Nonempty A] [Nonempty B] [Nonempty C]

theorem triple_deficit_nonneg {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) : 0 ≤ tripleDeficit ρ := by
  let u := finToTriple (A := A) (B := B) (C := C)
  have hR := hρ.submatrix u.injective
  have ht : (ρ.submatrix u u).trace = 1 := (Quantum.trace_reindex u ρ).trans htrace
  rw [← fin_triple_entropy hρ.isHermitian]
  exact conditionalInformation_nonneg hR ht

omit [Nonempty B] in
/-- Actual entropy-deficit stability with a supplied spectral sandwich.
The Fin theorem is transported through proved basis coherences. -/
theorem triple_conditional_stability {ρ : Matrix (A × B × C) (A × B × C) ℂ}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlower : algebraMap ℝ (Matrix (A × B × C) (A × B × C) ℂ) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (Matrix (A × B × C) (A × B × C) ℂ) M) :
    ‖tripleVectorDefect ρ‖^2 ≤
      Scalar.coefficient (2*(Real.log M-Real.log m))*tripleDeficit ρ -
        (tripleDeficit ρ)^2 := by
  let u := finToTriple (A := A) (B := B) (C := C)
  let R := ρ.submatrix u u
  have hR : R.PosDef := hρ.submatrix u.injective
  have ht : R.trace = 1 := (Quantum.trace_reindex u ρ).trans htrace
  have hlo := Quantum.reindex_mono u hlower
  have hhi := Quantum.reindex_mono u hupper
  rw [Quantum.algebraMap_reindex] at hlo hhi
  have hs := sub_le_sub_right (conditional_second_moment_bound hR ht hm hM hlo hhi)
    ((conditionalInformation R)^2)
  change conditionalVariance R ≤ _ at hs
  rw [← conditional_vector_defect_sq hR ht,
    fin_triple_vector_defect hρ.posSemidef, Quantum.hsReindex_norm,
    fin_triple_entropy hρ.isHermitian] at hs
  exact hs

end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
