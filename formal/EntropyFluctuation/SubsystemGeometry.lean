module

public import EntropyFluctuation.SharpnessSubsystems
public import EntropyFluctuation.InformationWidth
public import QICLean.Analysis.FunctionalCalculus.CfcConjugation

@[expose] public section

/-! State-weighted geometry for arbitrary actual subsystem factorizations.
The reduction and embedding maps here are the entrywise tensor maps, with
no axiomatized covariance or spectral-width assumptions. -/
namespace EntropyFluctuation.EntropyGradient
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {n a b : Type*} [Fintype n] [Fintype a] [Fintype b]
  [DecidableEq n] [DecidableEq a] [DecidableEq b]

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_posSemidef (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) : (reduce e ρ).PosSemidef := by
  rw [reduce_eq_sum]
  exact Matrix.posSemidef_sum _ fun _ _ => hρ.submatrix _

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
@[simp] theorem reduce_sub (e : n ≃ a × b) (X Y : Matrix n n ℂ) :
    reduce e (X-Y) = reduce e X - reduce e Y := by
  ext i j
  simp [reduce, sum_sub_distrib]

omit [Fintype n] [Fintype a] [DecidableEq n] [DecidableEq a] [DecidableEq b] in
theorem reduce_mono (e : n ≃ a × b) {X Y : Matrix n n ℂ} (h : X ≤ Y) :
    reduce e X ≤ reduce e Y := by
  have hp := reduce_posSemidef e (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h))
  simpa only [reduce_sub, sub_nonneg] using hp.nonneg

omit [DecidableEq b] in
@[simp] theorem reduce_algebraMap (e : n ≃ a × b) (r : ℝ) :
    reduce e (algebraMap ℝ (Matrix n n ℂ) r) =
      algebraMap ℝ (Matrix a a ℂ) ((Fintype.card b : ℝ)*r) := by
  ext i j
  simp [reduce, Matrix.algebraMap_matrix_apply, e.symm.injective.eq_iff, Prod.ext_iff]

omit [DecidableEq n] [DecidableEq a] in
theorem embed_mul (e : n ≃ a × b) (M N : Matrix a a ℂ) :
    embed e (M*N) = embed e M * embed e N := by
  unfold embed
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]

omit [Fintype n] [Fintype a] [Fintype b] [DecidableEq n] [DecidableEq a] in
@[simp] theorem embed_sub (e : n ≃ a × b) (M N : Matrix a a ℂ) :
    embed e (M-N) = embed e M - embed e N := by
  ext i j
  simp [embed, kroneckerMap_apply, sub_mul]

omit [Fintype b] in
@[simp] theorem embed_algebraMap (e : n ≃ a × b) (r : ℝ) :
    embed e (algebraMap ℝ (Matrix a a ℂ) r) = algebraMap ℝ (Matrix n n ℂ) r := by
  ext i j
  simp only [embed, Matrix.submatrix_apply, kroneckerMap_apply,
    Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · have he : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := by
      intro he
      exact h (e.injective (Prod.ext he.1 he.2))
    by_cases h₁ : (e i).1 = (e j).1
    · have h₂ : (e i).2 ≠ (e j).2 := fun h₂ => he ⟨h₁,h₂⟩
      simp [h,h₁,h₂]
    · simp [h,h₁]

omit [Fintype b] in
@[simp] theorem embed_zero (e : n ≃ a × b) : embed e (0 : Matrix a a ℂ) = 0 := by
  simpa using embed_algebraMap e 0

omit [Fintype b] in
@[simp] theorem embed_neg (e : n ≃ a × b) (M : Matrix a a ℂ) :
    embed e (-M) = -embed e M := by
  simpa using embed_sub e 0 M

omit [Fintype b] in
@[simp] theorem embed_real_scalar (e : n ≃ a × b) (r : ℝ) :
    embed e (r • (1 : Matrix a a ℂ)) = r • (1 : Matrix n n ℂ) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using embed_algebraMap e r

/-- Subsystem observables have exactly the reduced state covariance. -/
theorem subsystem_action_inner (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {M : Matrix a a ℂ} (N : Matrix a a ℂ)
    (hM : M.IsHermitian) :
    inner ℂ (Quantum.hsVector (embed e M * CFC.sqrt ρ))
      (Quantum.hsVector (embed e N * CFC.sqrt ρ)) =
    inner ℂ (Quantum.hsVector (M * CFC.sqrt (reduce e ρ)))
      (Quantum.hsVector (N * CFC.sqrt (reduce e ρ))) := by
  rw [Quantum.action_inner _ hρ (embed_hermitian e hM),
    Quantum.action_inner _ (reduce_posSemidef e hρ) hM,
    ← embed_mul, trace_embed_reduce]

theorem subsystem_action_norm (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {M : Matrix a a ℂ} (hM : M.IsHermitian) :
    ‖Quantum.hsVector (embed e M * CFC.sqrt ρ)‖ =
      ‖Quantum.hsVector (M * CFC.sqrt (reduce e ρ))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Quantum.action_norm_sq hρ (embed_hermitian e hM),
    Quantum.action_norm_sq (reduce_posSemidef e hρ) hM, pow_two,
    ← embed_mul, ← pow_two, trace_embed_reduce]

/-- The actual centered information vector of a subsystem, in the full state. -/
def subsystemInformationVector (e : n ≃ a × b) (ρ : Matrix n n ℂ) :
    EuclideanSpace ℂ (n × n) :=
  Quantum.hsVector (embed e (Quantum.centeredSelfInformation (reduce e ρ)
    (-(reduce e ρ * CFC.log (reduce e ρ)).trace.re)) * CFC.sqrt ρ)

theorem subsystemInformationVector_norm (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    ‖subsystemInformationVector e ρ‖ = ‖Quantum.selfInformationVector (reduce e ρ)‖ := by
  exact subsystem_action_norm e hρ (Quantum.centeredSelfInformation_hermitian _ _)

/-- The environment dimension cancels in the logarithmic width. -/
theorem subsystemInformationVector_norm_le [Nonempty b] (e : n ≃ a × b)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (hlower : algebraMap ℝ (Matrix n n ℂ) m ≤ ρ)
    (hupper : ρ ≤ algebraMap ℝ (Matrix n n ℂ) M) :
    ‖subsystemInformationVector e ρ‖ ≤ (Real.log M - Real.log m) / 2 := by
  have hb : 0 < (Fintype.card b : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlo := reduce_mono e hlower
  have hhi := reduce_mono e hupper
  rw [reduce_algebraMap] at hlo hhi
  have ht : (reduce e ρ).trace = 1 := (reduce_trace e ρ).trans htrace
  rw [subsystemInformationVector_norm e hρ.posSemidef]
  have hs := Quantum.selfInformationVector_norm_le (reduce_posDef e hρ) ht
    (mul_pos hb hm) (mul_le_mul_of_nonneg_left hmM hb.le) hlo hhi
  rw [Real.log_mul hb.ne' (hm.trans_le hmM).ne', Real.log_mul hb.ne' hm.ne'] at hs
  convert hs using 1
  ring

theorem subsystemInformationVector_norm_le_condition [Nonempty n] [Nonempty b]
    (e : n ≃ a × b) {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    ‖subsystemInformationVector e ρ‖ ≤ Quantum.logConditionWidth hρ / 2 := by
  rw [Quantum.logConditionWidth_eq]
  exact subsystemInformationVector_norm_le e hρ htrace (Quantum.leastEigenvalue_pos hρ)
    (Quantum.leastEigenvalue_le_greatest hρ) (Quantum.leastEigenvalue_algebraMap_le hρ)
    (Quantum.le_greatestEigenvalue_algebraMap hρ)

/-- Reality of a nested covariance follows from the actual reduced state. -/
theorem subsystem_self_covariance_real (e : n ≃ a × b) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) {L : Matrix a a ℂ} (hL : L.IsHermitian) :
    (inner ℂ (Quantum.hsVector (embed e L * CFC.sqrt ρ))
      (subsystemInformationVector e ρ)).im = 0 := by
  rw [subsystemInformationVector, subsystem_action_inner e hρ _ hL]
  exact Quantum.self_information_covariance_real (reduce_posSemidef e hρ) hL _

end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
