module

public import EntropyFluctuation.CovarianceTail
public import EntropyFluctuation.FiniteCoupling
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! An actual finite-dimensional isonormal Gaussian coupling, with its
Chernoff estimate, finite union bound, and shifted minimum-event comparison.
No Gaussian-tail inequality is introduced as a hypothesis. -/
namespace EntropyFluctuation.GaussianCoupling
open Finset MeasureTheory ProbabilityTheory
open scoped Classical RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The concrete isonormal coordinate under standard Gaussian measure. -/
def isonormal (v : E) (z : E) : ℝ := ⟪v, z⟫

/-- The concrete coordinate has centered Gaussian law with variance ||v||². -/
theorem isonormal_law (v : E) :
    (stdGaussian E).map (isonormal v) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  change (stdGaussian E).map (innerSL ℝ v) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm]

/-- The concrete process has exactly the intended covariance. -/
theorem isonormal_covariance (v w : E) :
    covariance (isonormal v) (isonormal w) (stdGaussian E) = ⟪v, w⟫ := by
  change covariance (fun z => ⟪v, z⟫) (fun z => ⟪w, z⟫) (stdGaussian E) = _
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian]
  rfl


/-- Orthogonal projection of the concrete standard Gaussian is the concrete
standard Gaussian of the subspace, even when the subspace is zero-dimensional. -/
theorem standardGaussian_projection (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply IsGaussian.ext
  · change (∫ x : S, x ∂((stdGaussian E).map S.orthogonalProjectionOnto)) =
      ∫ x : S, x ∂(stdGaussian S)
    rw [S.orthogonalProjectionOnto.integral_id_map IsGaussian.integrable_id,
      integral_id_stdGaussian, map_zero, integral_id_stdGaussian]
  · ext u v
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      covarianceBilin_stdGaussian, S.adjoint_orthogonalProjectionOnto]
    rfl

/-- A model contained in an r-dimensional real subspace has exactly the law
obtained by sampling that subspace's standard Gaussian. This justifies the
reduced number of Gaussian coordinates as a statement about joint laws. -/
theorem family_law_in_subspace {κ : Type*} [Fintype κ]
    (w : κ → E) (S : Submodule ℝ E) (hw : ∀ i, w i ∈ S) :
    (stdGaussian E).map (fun z i => isonormal (w i) z) =
      (stdGaussian S).map (fun z i => inner ℝ (⟨w i, hw i⟩ : S) z) := by
  rw [← standardGaussian_projection S, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z i
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (⟨w i, hw i⟩ : S) z).symm

/-- Its moment-generating function is the actual Gaussian MGF. -/
theorem isonormal_mgf (v : E) (t : ℝ) :
    mgf (isonormal v) (stdGaussian E) t = Real.exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  have hLaw : HasLaw (isonormal v) (gaussianReal 0 (‖v‖ ^ 2).toNNReal)
      (stdGaussian E) := {
    aemeasurable := by unfold isonormal; fun_prop
    map_eq := isonormal_law v
  }
  rw [mgf_gaussianReal hLaw]
  simp only [zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)]

/-- Exponential integrability needed for the Chernoff argument. -/
theorem isonormal_integrable_exp (v : E) (t : ℝ) :
    Integrable (fun z => Real.exp (t * isonormal v z)) (stdGaussian E) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖v‖ ^ 2).toNNReal) t
  rw [← isonormal_law v] at h
  apply h.comp_aemeasurable
  unfold isonormal
  fun_prop

/-- Chernoff's inequality, evaluated at the optimizing parameter, supplies
the one-sided bound at a common variance upper bound σ². -/
theorem isonormal_upper_tail (v : E) (σ ε : ℝ)
    (hσ : 0 < σ) (hv : ‖v‖ ≤ σ) (hε : 0 ≤ ε) :
    (stdGaussian E).real {z | ε ≤ isonormal v z} ≤
      Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  have ht : 0 ≤ ε / σ ^ 2 := div_nonneg hε (sq_nonneg σ)
  have h := measure_ge_le_exp_mul_mgf (μ := stdGaussian E)
    (X := isonormal v) ε ht (isonormal_integrable_exp v (ε / σ ^ 2))
  rw [isonormal_mgf, ← Real.exp_add] at h
  calc
    _ ≤ Real.exp (-(ε / σ ^ 2) * ε + ‖v‖ ^ 2 * (ε / σ ^ 2) ^ 2 / 2) := h
    _ ≤ Real.exp (-(ε / σ ^ 2) * ε + σ ^ 2 * (ε / σ ^ 2) ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      gcongr
    _ = _ := by
      congr 1
      field_simp
      ring

/-- Two-sided Gaussian tail obtained from the two proved one-sided bounds. -/
theorem isonormal_absolute_tail (v : E) (σ ε : ℝ)
    (hσ : 0 < σ) (hv : ‖v‖ ≤ σ) (hε : 0 ≤ ε) :
    (stdGaussian E).real {z | ε < |isonormal v z|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * σ ^ 2)) := by
  have hs : {z | ε < |isonormal v z|} ⊆
      {z | ε ≤ isonormal v z} ∪ {z | ε ≤ isonormal (-v) z} := by
    intro z hz
    change ε < |isonormal v z| at hz
    by_cases hz0 : 0 ≤ isonormal v z
    · left
      exact (by simpa only [abs_of_nonneg hz0] using hz : ε < isonormal v z).le
    · right
      change ε ≤ isonormal (-v) z
      have hz1 : isonormal v z < 0 := lt_of_not_ge hz0
      simpa only [isonormal, inner_neg_left] using
        (by simpa only [abs_of_neg hz1] using hz : ε < -isonormal v z).le
  calc
    _ ≤ (stdGaussian E).real
        ({z | ε ≤ isonormal v z} ∪ {z | ε ≤ isonormal (-v) z}) := measureReal_mono hs
    _ ≤ (stdGaussian E).real {z | ε ≤ isonormal v z} +
        (stdGaussian E).real {z | ε ≤ isonormal (-v) z} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * σ ^ 2)) + Real.exp (-ε ^ 2 / (2 * σ ^ 2)) :=
      add_le_add (isonormal_upper_tail v σ ε hσ hv hε)
        (isonormal_upper_tail (-v) σ ε hσ (by simpa only [norm_neg] using hv) hε)
    _ = _ := by ring

/-- Explicit simultaneous-coupling threshold. -/
abbrev threshold := Coupling.threshold

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A proved union bound for the actual coupled Gaussian vector families.
The zero-error endpoint is included without division by zero. -/
theorem coupling_bad_probability (v w : ι → E) (σ α : ℝ)
    (hσ : 0 ≤ σ) (herr : ∀ i, ‖v i - w i‖ ≤ σ)
    (hα : 0 < α) (hα1 : α < 1) :
    (stdGaussian E).real {z | ∃ i,
      threshold (Fintype.card ι) σ α < |isonormal (v i) z - isonormal (w i) z|} ≤ α := by
  by_cases hσ0 : σ = 0
  · have heq (i : ι) : v i = w i := by
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hσ0 ▸ herr i) (norm_nonneg _)))
    simpa [heq, threshold, Coupling.threshold, hσ0] using hα.le
  have hσp : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  have hset : {z | ∃ i,
      threshold (Fintype.card ι) σ α < |isonormal (v i) z - isonormal (w i) z|} =
      ⋃ i, {z | threshold (Fintype.card ι) σ α < |isonormal (v i - w i) z|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, isonormal, inner_sub_left]
  rw [hset]
  calc
    _ ≤ ∑ i, (stdGaussian E).real
        {z | threshold (Fintype.card ι) σ α < |isonormal (v i - w i) z|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp
        (-(threshold (Fintype.card ι) σ α) ^ 2 / (2 * σ ^ 2)) := by
      apply sum_le_sum
      intro i _
      exact isonormal_absolute_tail (v i - w i) σ _ hσp (herr i)
        (Coupling.threshold_nonneg _ _ _ hσ)
    _ = α := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact Coupling.threshold_tail_identity _ Fintype.card_pos σ α hσp hα hα1

/-- The event that the minimum of a finite nonempty family is at least a threshold. -/
def minimumEvent (v : ι → E) (r : ℝ) : Set E :=
  Coupling.minimumEvent (fun i => isonormal (v i)) r

/-- Fully proved shifted minimum-event comparison for the explicit Gaussian
coupling, including degenerate covariance and zero reconstruction error. -/
theorem minimum_probability_comparison (v w : ι → E) (σ α r : ℝ)
    (hσ : 0 ≤ σ) (herr : ∀ i, ‖v i - w i‖ ≤ σ)
    (hα : 0 < α) (hα1 : α < 1) :
    (stdGaussian E).real (minimumEvent w (r + threshold (Fintype.card ι) σ α)) - α ≤
        (stdGaussian E).real (minimumEvent v r) ∧
      (stdGaussian E).real (minimumEvent v r) ≤
        (stdGaussian E).real (minimumEvent w (r - threshold (Fintype.card ι) σ α)) + α := by
  exact Coupling.shifted_minimum_comparison
    (fun i => isonormal (v i)) (fun i => isonormal (w i)) (stdGaussian E) α
    (threshold (Fintype.card ι) σ α) r (coupling_bad_probability v w σ α hσ herr hα hα1)


section Lattice
open EntropyFluctuation.LatticeStability
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reconstruction commutes with every real isonormal coordinate, so
each model sample is exactly a scalar ideal valuation with one baseline. -/
theorem model_sample (f : L → E) (x : L) (z : E) :
    isonormal (latticeModel f x) z = latticeModel (fun y => isonormal (f y) z) x := by
  simp only [isonormal, latticeModel, lowerModel, Function.comp_apply,
    inner_add_left, inner_sub_left, sum_inner]

/-- The paper's lattice Gaussian comparison, with the displayed threshold
constructed from the proved Birkhoff reconstruction and an actual Gaussian
measure. The all-cuts event is the minimum survival event. -/
theorem lattice_minimum_comparison (f : L → E) (δ α r : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ)
    (hα : 0 < α) (hα1 : α < 1) :
    let σ := ((Fintype.card (Irreducibles L) - 1 : ℕ) : ℝ) * δ
    (stdGaussian E).real
        (minimumEvent (latticeModel f) (r + threshold (Fintype.card L) σ α)) - α ≤
      (stdGaussian E).real (minimumEvent f r) ∧
    (stdGaussian E).real (minimumEvent f r) ≤
      (stdGaussian E).real
        (minimumEvent (latticeModel f) (r - threshold (Fintype.card L) σ α)) + α := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hmod ⊥ ⊥)
  have hσ : 0 ≤ ((Fintype.card (Irreducibles L) - 1 : ℕ) : ℝ) * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ
  have herr (x : L) : ‖f x - latticeModel f x‖ ≤
      ((Fintype.card (Irreducibles L) - 1 : ℕ) : ℝ) * δ := by
    have hk : irreducibleCard x ≤ Fintype.card (Irreducibles L) :=
      Finset.card_le_univ _
    exact (finite_distributive_error f δ hmod x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right hk 1) hδ)
  exact minimum_probability_comparison f (latticeModel f) _ α r hσ herr hα hα1

end Lattice

end
end EntropyFluctuation.GaussianCoupling

end -- Palomar public export section
