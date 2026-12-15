module

public import EntropyFluctuation.ConditionalVectorDefinitions
public import EntropyFluctuation.InformationWidth

@[expose] public section

/-! Concrete marginal embeddings preserve state-weighted covariance and the
logarithmic width bounds used in network cut models. -/
namespace EntropyFluctuation.ConditionalTraceMass
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {dA dB dC : ℕ}

@[simp] theorem liftAB_zero :
    liftAB (dC := dC) (0 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) = 0 := by
  simpa using liftAB_algebraMap (dA := dA) (dB := dB) (dC := dC) 0

@[simp] theorem liftAB_neg (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    liftAB (dC := dC) (-M) = -liftAB M := by
  simpa using liftAB_sub (dC := dC) 0 M

@[simp] theorem liftAB_real_scalar (r : ℝ) :
    liftAB (dC := dC) (r • (1 : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)) =
      r • (1 : MatABC dA dB dC) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    liftAB_algebraMap (dA := dA) (dB := dB) (dC := dC) r

theorem liftAB_mul (M N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    liftAB (dC := dC) (M*N) = liftAB M * liftAB N := by
  unfold liftAB
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

@[simp] theorem liftB_zero :
    liftB (dA := dA) (dC := dC) (0 : Matrix (Fin dB) (Fin dB) ℂ) = 0 := by
  simpa using liftB_algebraMap (dA := dA) (dB := dB) (dC := dC) 0

@[simp] theorem liftB_neg (M : Matrix (Fin dB) (Fin dB) ℂ) :
    liftB (dA := dA) (dC := dC) (-M) = -liftB M := by
  simpa using liftB_sub (dA := dA) (dC := dC) 0 M

@[simp] theorem liftB_real_scalar (r : ℝ) :
    liftB (dA := dA) (dC := dC) (r • (1 : Matrix (Fin dB) (Fin dB) ℂ)) =
      r • (1 : MatABC dA dB dC) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    liftB_algebraMap (dA := dA) (dB := dB) (dC := dC) r

/-- Actual marginal pairing isometry. -/
theorem marginalAB_action_inner {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef)
    {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}
    (N : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hM : M.IsHermitian) :
    inner ℂ (Quantum.hsVector (liftAB M * CFC.sqrt ρ))
      (Quantum.hsVector (liftAB N * CFC.sqrt ρ)) =
    inner ℂ (Quantum.hsVector (M * CFC.sqrt (marginalAB ρ)))
      (Quantum.hsVector (N * CFC.sqrt (marginalAB ρ))) := by
  rw [Quantum.action_inner _ hρ (liftAB_hermitian hM),
    Quantum.action_inner _ (marginalAB_posSemidef hρ) hM,
    ← liftAB_mul, trace_mul_liftAB]

theorem marginalAB_action_norm {ρ : MatABC dA dB dC}
    (hρ : ρ.PosSemidef)
    {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hM : M.IsHermitian) :
    ‖Quantum.hsVector (liftAB M * CFC.sqrt ρ)‖ =
      ‖Quantum.hsVector (M * CFC.sqrt (marginalAB ρ))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Quantum.action_norm_sq hρ (liftAB_hermitian hM),
    Quantum.action_norm_sq (marginalAB_posSemidef hρ) hM, pow_two,
    ← liftAB_mul, ← pow_two, trace_mul_liftAB]

theorem vectorAB_as_lift (ρ : MatABC dA dB dC) :
    vectorAB ρ = Quantum.hsVector
      (liftAB (Quantum.centeredSelfInformation (marginalAB ρ) (entropy (marginalAB ρ))) *
        CFC.sqrt ρ) := by
  simp only [vectorAB, centeredVector, Quantum.centeredSelfInformation,
    liftAB_sub, liftAB_neg, liftAB_real_scalar]

theorem vectorB_as_lift (ρ : MatABC dA dB dC) :
    vectorB ρ = Quantum.hsVector
      (liftB (Quantum.centeredSelfInformation (marginalB ρ) (entropy (marginalB ρ))) *
        CFC.sqrt ρ) := by
  simp only [vectorB, centeredVector, Quantum.centeredSelfInformation,
    liftB_sub, liftB_neg, liftB_real_scalar]

/-- Global and reduced information-vector norms agree exactly. -/
theorem vectorAB_norm {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) :
    ‖vectorAB ρ‖ = ‖Quantum.selfInformationVector (marginalAB ρ)‖ := by
  rw [vectorAB_as_lift,
    marginalAB_action_norm hρ (Quantum.centeredSelfInformation_hermitian _ _)]
  rfl

/-- The global spectral sandwich gives the same marginal log-width bound. -/
theorem vectorAB_norm_le [NeZero dA] [NeZero dB] [NeZero dC]
    {ρ : MatABC dA dB dC} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hlower : algebraMap ℝ (MatABC dA dB dC) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (MatABC dA dB dC) M) :
    ‖vectorAB ρ‖ ≤ (Real.log M - Real.log m) / 2 := by
  have hdC : 0 < (dC : ℝ) := by exact_mod_cast NeZero.pos dC
  have hlo := marginalAB_mono hlower
  have hhi := marginalAB_mono hupper
  rw [marginalAB_algebraMap] at hlo hhi
  have ht : (marginalAB ρ).trace = 1 := (trace_marginalAB ρ).trans htrace
  rw [vectorAB_norm hρ.posSemidef]
  have hs := Quantum.selfInformationVector_norm_le (marginalAB_posDef hρ) ht
    (mul_pos hdC hm) (mul_le_mul_of_nonneg_left hmM hdC.le) hlo hhi
  rw [Real.log_mul hdC.ne' (hm.trans_le hmM).ne', Real.log_mul hdC.ne' hm.ne'] at hs
  convert hs using 1
  ring

/-- A nested covariance reduces to a marginal whose own log commutes with it. -/
theorem nested_B_AB_covariance_real {ρ : MatABC dA dB dC} (hρ : ρ.PosSemidef) :
    (inner ℂ (vectorB ρ) (vectorAB ρ)).im = 0 := by
  let LB := Quantum.centeredSelfInformation (marginalB ρ) (entropy (marginalB ρ))
  have hLB : LB.IsHermitian := Quantum.centeredSelfInformation_hermitian _ _
  have hM : ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ LB).IsHermitian := by
    change ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ LB)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hLB.eq]
  rw [vectorB_as_lift, vectorAB_as_lift]
  change (inner ℂ (Quantum.hsVector (liftB LB * CFC.sqrt ρ)) _).im = 0
  rw [← liftAB_one_kronecker, marginalAB_action_inner hρ _ hM]
  exact Quantum.self_information_covariance_real (marginalAB_posSemidef hρ) hM _

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
