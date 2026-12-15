module

public import EntropyFluctuation.SharpnessConditionalFamily
public import QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef

@[expose] public section

/-!
# Singular strong-subadditivity saturation and actual information vectors

The validity hypothesis of the general active-constraint principle is supplied
by the complete positive-semidefinite SSA proof in the vendored QICLean module.
All marginal identifications are actual finite partial traces.
-/

namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {dA dB dC : ℕ}

/-- Strong subadditivity in the actual trace-log definitions, on the full
positive-semidefinite trace-one domain. -/
theorem conditionalInformation_nonneg_posSemidef {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) : 0 ≤ conditionalInformation ρ := by
  have hs := strong_subadditivity_general ρ ⟨hρ,htrace⟩
  simp only [vonNeumannEntropy_eq_neg_trace_mul_log] at hs
  change entropy ρ+entropy (marginalB ρ) ≤
    entropy (marginalAB ρ)+entropy (marginalBC ρ) at hs
  rw [conditionalInformation_eq_entropies]
  linarith

/-- Exact conditional modular valuation for arbitrary density matrices,
including singular global states and singular marginals. -/
theorem conditional_vector_exact_posSemidef {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hI : conditionalInformation ρ = 0) :
    vectorAB ρ+vectorBC ρ = vectorB ρ+vectorABC ρ :=
  ConditionalSaturation.conditional_vector_exact_of_validity
    (fun _ hσ ht => conditionalInformation_nonneg_posSemidef hσ ht) hρ htrace hI

/-- The support-defined logarithmic SSA defect annihilates the actual
square-root state, without a spectral gap hypothesis. -/
theorem conditional_log_defect_zero_action {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hI : conditionalInformation ρ = 0) :
    informationOperator ρ*CFC.sqrt ρ = 0 := by
  have he := conditional_vector_exact_posSemidef hρ htrace hI
  have hz : vectorAB ρ+vectorBC ρ-vectorB ρ-vectorABC ρ = 0 := by rw [he]; abel
  rw [conditional_vector_defect,hI,zero_smul,sub_zero] at hz
  exact (Quantum.hsVector_eq_zero_iff _).mp hz

/-- Both genuine conditional information moments vanish at exact SSA
saturation even when the underlying density matrix has a kernel. -/
theorem conditional_moments_zero_posSemidef {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) (hI : conditionalInformation ρ = 0) :
    conditionalSecondMoment ρ = 0 ∧ conditionalVariance ρ = 0 := by
  have hK : (informationOperator ρ).IsHermitian :=
    (show (CFC.log ρ).IsHermitian from IsSelfAdjoint.log.isHermitian).sub
      (conditionalLog_hermitian ρ)
  have hn := Quantum.action_norm_sq hρ hK
  rw [conditional_log_defect_zero_action hρ htrace hI,Quantum.hsVector_zero,norm_zero,
    zero_pow (by decide : 2≠0)] at hn
  have hQ : conditionalSecondMoment ρ = 0 := hn.symm
  exact ⟨hQ,by simp only [conditionalVariance,hQ,hI,zero_pow (by decide : 2≠0),sub_zero]⟩

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
