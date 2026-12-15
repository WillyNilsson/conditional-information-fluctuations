module

public import EntropyFluctuation.CanonicalCutGeometry

@[expose] public section

/-! Exact covariance transport from a top marginal to any larger ambient
positive semidefinite state. In particular, a faithful top marginal may
have a singular ambient state or a pure-state purification. -/
namespace EntropyFluctuation.TensorSubsystems
open Matrix EntropyGradient
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {n a b c d u v : Type*}
variable [Fintype n] [Fintype a] [Fintype b] [Fintype c] [Fintype d] [Fintype u] [Fintype v]
variable [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]
variable [DecidableEq u] [DecidableEq v]

/-- Actual information-vector covariance is unchanged by embedding both
subsystems of a top marginal into the same larger state. No faithfulness
assumption on the larger state is required. -/
theorem ambient_information_covariance (e : n ≃ a × b) (f : a ≃ c × d) (g : a ≃ u × v)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    inner ℂ (subsystemInformationVector (composeFactor e f) ρ)
      (subsystemInformationVector (composeFactor e g) ρ) =
    inner ℂ (subsystemInformationVector f (reduce e ρ))
      (subsystemInformationVector g (reduce e ρ)) := by
  simp only [informationVector_eq, observable_compose]
  exact subsystem_action_inner e hρ (observable g (reduce e ρ)) (observable_hermitian _ _)

/-- The real Gram covariance used in the lattice and Gaussian theorems
has the same exact ambient-state invariance. -/
theorem ambient_information_real_covariance (e : n ≃ a × b) (f : a ≃ c × d) (g : a ≃ u × v)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    inner ℝ (subsystemInformationVector (composeFactor e f) ρ)
      (subsystemInformationVector (composeFactor e g) ρ) =
    inner ℝ (subsystemInformationVector f (reduce e ρ))
      (subsystemInformationVector g (reduce e ρ)) := by
  simp only [CanonicalCuts.hs_real_inner, ambient_information_covariance e f g hρ]

end
end EntropyFluctuation.TensorSubsystems

end -- Palomar public export section
