module

public import EntropyFluctuation.LatticeStability
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A proved variational covariance-tail inequality. The spectral step is
proved from projection weights and an elementary weighted rearrangement,
rather than postulated as an imported low-rank approximation principle. -/
namespace EntropyFluctuation.CovarianceTail
open Finset
open scoped Classical RealInnerProductSpace
noncomputable section

/-- Fractional weights in [0,1] with limited total mass cannot beat the
largest entries of an antitone nonnegative sequence. -/
theorem weighted_top_bound {n : ℕ} (a w : Fin n → ℝ) (r : ℕ)
    (ha : ∀ i, 0 ≤ a i) (hanti : Antitone a)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hmass : ∑ i, w i ≤ r) :
    ∑ i, a i * w i ≤ ∑ i, if i.val < r then a i else 0 := by
  by_cases hr : n ≤ r
  · apply sum_le_sum
    intro i _
    have hi : i.val < r := lt_of_lt_of_le i.isLt hr
    simp only [hi, ite_eq_left]
    nlinarith [mul_nonneg (ha i) (sub_nonneg.mpr (hw1 i))]
  · have hrn : r < n := Nat.lt_of_not_ge hr
    let c := a ⟨r, hrn⟩
    have hc : 0 ≤ c := ha _
    have hpoint (i : Fin n) :
        a i * w i ≤ (if i.val < r then a i else 0) +
          c * (w i - if i.val < r then 1 else 0) := by
      by_cases hi : i.val < r
      · have hai : c ≤ a i := hanti (show i ≤ ⟨r, hrn⟩ from hi.le)
        simp only [hi, ite_eq_left]
        nlinarith [mul_nonneg (sub_nonneg.mpr hai) (sub_nonneg.mpr (hw1 i))]
      · have hai : a i ≤ c := hanti (show (⟨r, hrn⟩ : Fin n) ≤ i from Nat.le_of_not_gt hi)
        simp only [ite_eq_right hi, sub_zero, zero_add]
        exact mul_le_mul_of_nonneg_right hai (hw0 i)
    have hind : (∑ i : Fin n, if i.val < r then (1 : ℝ) else 0) = r := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one, Fin.card_filter_val_lt,
        min_eq_right hrn.le]
    calc
      _ ≤ ∑ i, ((if i.val < r then a i else 0) +
          c * (w i - if i.val < r then 1 else 0)) := sum_le_sum (fun i _ => hpoint i)
      _ = (∑ i, if i.val < r then a i else 0) + c * ((∑ i, w i) - r) := by
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, hind]
      _ ≤ _ := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hmass)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

/-- The expected projection weight in an orthonormal basis sums to the
actual dimension of the projected subspace. -/
theorem projection_weight_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (S : Submodule ℝ E) :
    ∑ i, ‖S.orthogonalProjectionOnto (b i)‖ ^ 2 = Module.finrank ℝ S := by
  let c := stdOrthonormalBasis ℝ S
  calc
    _ = ∑ i, ∑ j : Fin (Module.finrank ℝ S),
        ⟪c j, S.orthogonalProjectionOnto (b i)⟫ ^ 2 := by
      apply sum_congr rfl
      intro i _
      exact (c.sum_sq_inner_right _).symm
    _ = ∑ j : Fin (Module.finrank ℝ S), ∑ i,
        ⟪(c j : E), b i⟫ ^ 2 := by
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [sum_comm]
    _ = ∑ j : Fin (Module.finrank ℝ S), ‖(c j : E)‖ ^ 2 := by
      apply sum_congr rfl
      intro j _
      exact b.sum_sq_inner_left _
    _ = _ := by
      simp only [Submodule.norm_coe, c.norm_eq_one, one_pow, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Each squared projection of a unit basis vector lies in [0,1]. -/
theorem projection_weight_le_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (S : Submodule ℝ E) (i : ι) :
    ‖S.orthogonalProjectionOnto (b i)‖ ^ 2 ≤ 1 := by
  have h := S.norm_orthogonalProjectionOnto_apply_le (b i)
  rw [b.norm_eq_one] at h
  nlinarith [norm_nonneg (S.orthogonalProjectionOnto (b i))]

private theorem inner_projection (S : Submodule ℝ E) (x : E) :
    ⟪x, S.starProjection x⟫ = ‖S.orthogonalProjectionOnto x‖ ^ 2 := by
  simpa only [RCLike.re_to_real, real_inner_comm] using S.re_inner_starProjection_eq_normSq x

/-- The trace of a projected symmetric operator is the eigenvalue-weighted
sum of its actual orthogonal projection weights. -/
theorem projected_trace (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (S : Submodule ℝ E) :
    LinearMap.trace ℝ E (S.starProjection.toLinearMap ∘ₗ T) =
      ∑ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i *
        ‖S.orthogonalProjectionOnto (hT.eigenvectorBasis rfl i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ (hT.eigenvectorBasis rfl)]
  apply sum_congr rfl
  intro i _
  simp only [LinearMap.comp_apply, hT.apply_eigenvectorBasis,
    ContinuousLinearMap.coe_coe, map_smul, real_inner_smul_right, inner_projection,
    RCLike.ofReal_real_eq_id, id_eq]

/-- Actual sorted eigenvalue tail. -/
def spectralTail (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (r : ℕ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), if r ≤ i.val then hT.eigenvalues rfl i else 0

/-- Variational spectral bound for an actual orthogonal projector. -/
theorem spectralTail_le_residual_trace (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ hT.eigenvalues rfl i)
    (S : Submodule ℝ E) :
    spectralTail T hT (Module.finrank ℝ S) ≤
      LinearMap.trace ℝ E T - LinearMap.trace ℝ E (S.starProjection.toLinearMap ∘ₗ T) := by
  let b := hT.eigenvectorBasis rfl
  have h := weighted_top_bound (hT.eigenvalues rfl)
    (fun i => ‖S.orthogonalProjectionOnto (b i)‖ ^ 2) (Module.finrank ℝ S)
    hpos (hT.eigenvalues_antitone rfl) (fun i => sq_nonneg _)
    (projection_weight_le_one b S) (projection_weight_sum b S).le
  have hsplit : (∑ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i) =
      (∑ i : Fin (Module.finrank ℝ E),
        if i.val < Module.finrank ℝ S then hT.eigenvalues rfl i else 0) +
      spectralTail T hT (Module.finrank ℝ S) := by
    rw [spectralTail, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val < Module.finrank ℝ S
    · simp [hi, Nat.not_le.mpr hi]
    · simp [hi, Nat.le_of_not_gt hi]
  have htrace : LinearMap.trace ℝ E T =
      ∑ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.trace_eq_sum_eigenvalues rfl
  rw [htrace, projected_trace T hT S]
  change (∑ i : Fin (Module.finrank ℝ E), hT.eigenvalues rfl i *
    ‖S.orthogonalProjectionOnto (hT.eigenvectorBasis rfl i)‖ ^ 2) ≤ _ at h
  linarith


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [FiniteDimensional ℝ F]

/-- The actual Gram operator of a synthesis map. -/
def gram (V : F →ₗ[ℝ] E) : F →ₗ[ℝ] F := V.adjoint ∘ₗ V

/-- The Gram operator is symmetric by the defining adjoint identities. -/
theorem gram_isSymmetric (V : F →ₗ[ℝ] E) : (gram V).IsSymmetric := by
  intro x y
  simp only [gram, LinearMap.comp_apply, LinearMap.adjoint_inner_left,
    LinearMap.adjoint_inner_right]

/-- The eigenvalues of the actual Gram operator are nonnegative. -/
theorem gram_eigenvalues_nonneg (V : F →ₗ[ℝ] E)
    (i : Fin (Module.finrank ℝ F)) :
    0 ≤ (gram_isSymmetric V).eigenvalues rfl i := by
  let b := (gram_isSymmetric V).eigenvectorBasis rfl
  have h : 0 ≤ ⟪b i, gram V (b i)⟫ := by
    simp only [gram, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    positivity
  rw [(gram_isSymmetric V).apply_eigenvectorBasis] at h
  change 0 ≤ ⟪b i, (gram_isSymmetric V).eigenvalues rfl i • b i⟫ at h
  simpa only [real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one,
    one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq] using h

/-- The Gram trace is exactly the squared reconstruction energy in any
orthonormal input basis. -/
theorem trace_gram {ι : Type*} [Fintype ι]
    (V : F →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ F) :
    LinearMap.trace ℝ F (gram V) = ∑ i, ‖V (b i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply sum_congr rfl
  intro i _
  simp only [gram, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- Input and output orthonormal expansions give the same Hilbert--Schmidt
energy. This identity is proved from cyclicity of the actual finite trace. -/
theorem energy_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : F →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ F)
    (c : OrthonormalBasis κ ℝ E) :
    (∑ i, ‖V (b i)‖ ^ 2) = ∑ j, ‖V.adjoint (c j)‖ ^ 2 := by
  rw [← trace_gram V b, ← trace_gram V.adjoint c]
  simp only [gram, LinearMap.adjoint_adjoint]
  exact LinearMap.trace_comp_comm' V V.adjoint

/-- A projected Gram trace is the actual projected adjoint energy. -/
theorem projected_gram_trace {κ : Type*} [Fintype κ]
    (V : F →ₗ[ℝ] E) (S : Submodule ℝ F)
    (c : OrthonormalBasis κ ℝ E) :
    LinearMap.trace ℝ F (S.starProjection.toLinearMap ∘ₗ gram V) =
      ∑ j, ‖S.orthogonalProjectionOnto (V.adjoint (c j))‖ ^ 2 := by
  rw [gram, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' V (S.starProjection.toLinearMap ∘ₗ V.adjoint),
    LinearMap.trace_eq_sum_inner _ c]
  apply sum_congr rfl
  intro j _
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  rw [← V.adjoint_inner_left, inner_projection]

/-- The entire eigenvalue tail beyond the rank of an arbitrary approximation
is bounded by its actual squared reconstruction error. The proof supplies
the spectral variational step, kernel projection, and Parseval identities. -/
theorem gram_tail_le_error {ι : Type*} [Fintype ι]
    (V A : F →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ F) :
    spectralTail (gram V) (gram_isSymmetric V) (Module.finrank ℝ A.range) ≤
      ∑ i, ‖V (b i) - A (b i)‖ ^ 2 := by
  let K := A.ker
  let c := stdOrthonormalBasis ℝ E
  have hdim : Module.finrank ℝ Kᗮ = Module.finrank ℝ A.range := by
    have h₁ := K.finrank_add_finrank_orthogonal
    have h₂ := A.finrank_range_add_finrank_ker
    dsimp [K] at h₁ ⊢
    omega
  have h := spectralTail_le_residual_trace (gram V) (gram_isSymmetric V)
    (gram_eigenvalues_nonneg V) Kᗮ
  rw [hdim] at h
  have hproj : Kᗮ.starProjection.toLinearMap ∘ₗ gram V =
      gram V - K.starProjection.toLinearMap ∘ₗ gram V := by
    ext x
    simp only [Submodule.starProjection_orthogonal, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
  have hzero (x : E) : K.starProjection (A.adjoint x) = 0 := by
    apply K.starProjection_apply_eq_zero_iff.mpr
    rw [show K = A.ker from rfl, A.orthogonal_ker]
    exact ⟨x, rfl⟩
  have heq (x : E) :
      K.orthogonalProjectionOnto (V.adjoint x) =
        K.orthogonalProjectionOnto ((V - A).adjoint x) := by
    apply Subtype.ext
    change K.starProjection (V.adjoint x) = K.starProjection ((V - A).adjoint x)
    simp only [map_sub, LinearMap.sub_apply, hzero, sub_zero]
  calc
    _ ≤ LinearMap.trace ℝ F (gram V) -
        LinearMap.trace ℝ F (Kᗮ.starProjection.toLinearMap ∘ₗ gram V) := h
    _ = LinearMap.trace ℝ F (K.starProjection.toLinearMap ∘ₗ gram V) := by
      rw [hproj, map_sub]
      ring
    _ = ∑ j, ‖K.orthogonalProjectionOnto (V.adjoint (c j))‖ ^ 2 :=
      projected_gram_trace V K c
    _ ≤ ∑ j, ‖(V - A).adjoint (c j)‖ ^ 2 := by
      apply sum_le_sum
      intro j _
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_orthogonalProjectionOnto_apply_le _) 2
    _ = ∑ i, ‖(V - A) (b i)‖ ^ 2 := (energy_adjoint (V - A) b c).symm
    _ = _ := by simp only [LinearMap.sub_apply]

/-- Increasing the retained rank only decreases a nonnegative spectral tail. -/
theorem spectralTail_antitone (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    (hpos : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ hT.eigenvalues rfl i) :
    Antitone (spectralTail T hT) := by
  intro r s hrs
  apply sum_le_sum
  intro i _
  by_cases hs : s ≤ i.val
  · simp only [ite_eq_left hs, ite_eq_left (hrs.trans hs)]
    exact le_rfl
  · simp only [ite_eq_right hs]
    split_ifs with hr
    · exact hpos i
    · exact le_rfl

/-- Rank upper bounds can be used without padding the approximation. -/
theorem gram_tail_le_error_of_rank_le {ι : Type*} [Fintype ι]
    (V A : F →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ F) (r : ℕ)
    (hr : Module.finrank ℝ A.range ≤ r) :
    spectralTail (gram V) (gram_isSymmetric V) r ≤
      ∑ i, ‖V (b i) - A (b i)‖ ^ 2 :=
  (spectralTail_antitone (gram V) (gram_isSymmetric V)
    (gram_eigenvalues_nonneg V) hr).trans (gram_tail_le_error V A b)


section VectorFamilies
variable {ι : Type*} [Fintype ι]

/-- The actual synthesis operator of a finite vector family in canonical
Euclidean coordinates. -/
def synthesis (v : ι → E) : EuclideanSpace ℝ ι →ₗ[ℝ] E :=
  (EuclideanSpace.basisFun ι ℝ).toBasis.constr ℝ v

omit [FiniteDimensional ℝ E] in
/-- Synthesis sends each canonical orthonormal coordinate to its input vector. -/
theorem synthesis_basis (v : ι → E) (i : ι) :
    synthesis v (EuclideanSpace.basisFun ι ℝ i) = v i := by
  exact (EuclideanSpace.basisFun ι ℝ).toBasis.constr_basis ℝ v i

/-- The proved Gram operator has precisely the desired covariance entries.
This ties the spectral theorem to the matrix of vector inner products. -/
theorem gram_matrix_entry (v : ι → E) (i j : ι) :
    LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis (gram (synthesis v)) i j =
        ⟪v i, v j⟫ := by
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    gram, LinearMap.comp_apply, LinearMap.adjoint_inner_right, synthesis_basis]

/-- Actual sorted eigenvalue tail of the Gram matrix of a vector family. -/
def covarianceTail (v : ι → E) (r : ℕ) : ℝ :=
  spectralTail (gram (synthesis v)) (gram_isSymmetric (synthesis v)) r

/-- Any vector family in a subspace of dimension at most r supplies a
rigorous upper bound on the actual Gram covariance tail. -/
theorem covariance_tail_le_error_of_mem (v w : ι → E)
    (S : Submodule ℝ E) (r : ℕ) (hdim : Module.finrank ℝ S ≤ r)
    (hw : ∀ i, w i ∈ S) :
    covarianceTail v r ≤ ∑ i, ‖v i - w i‖ ^ 2 := by
  have hrange : (synthesis w).range ≤ S := by
    rw [synthesis, Module.Basis.constr_range]
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hw i)
  have h := gram_tail_le_error_of_rank_le (synthesis v) (synthesis w)
    (EuclideanSpace.basisFun ι ℝ) r ((Submodule.finrank_mono hrange).trans hdim)
  simpa only [synthesis_basis, covarianceTail] using h

end VectorFamilies

section LatticeCovariance
open EntropyFluctuation.LatticeStability
variable {L : Type*} [DistribLattice L] [OrderBot L] [Fintype L]

/-- Full finite-distributive-lattice covariance compression: approximate
modularity bounds the actual eigenvalue tail beyond m+1 dimensions, where
m is the proved Birkhoff join-irreducible count. -/
theorem finite_distributive_covariance_tail (f : L → E) (δ : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ) :
    covarianceTail f (Fintype.card (Irreducibles L) + 1) ≤
      δ ^ 2 * ∑ x : L, (((irreducibleCard x - 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨S, _hS, hdim, happrox⟩ := finite_distributive_approximation f δ hmod
  choose w hw herr using happrox
  calc
    _ ≤ ∑ x, ‖f x - w x‖ ^ 2 :=
      covariance_tail_le_error_of_mem f w S _ hdim hw
    _ ≤ ∑ x : L, (((irreducibleCard x - 1 : ℕ) : ℝ) ^ 2) * δ ^ 2 := by
      apply sum_le_sum
      intro x _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (herr x) 2
    _ = _ := by rw [← sum_mul, mul_comm]

/-- For an actual cut lattice embedded into h helper coordinates, the
retained dimension is at most h+1 with no doubling from real covariance. -/
theorem cut_lattice_covariance_tail {H : Type*} [Fintype H]
    (e : LatticeHom L (Finset H)) (he : Function.Injective e)
    (f : L → E) (δ : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ δ) :
    covarianceTail f (Fintype.card H + 1) ≤
      δ ^ 2 * ∑ x : L, (((irreducibleCard x - 1 : ℕ) : ℝ) ^ 2) := by
  have htail := spectralTail_antitone (gram (synthesis f))
    (gram_isSymmetric (synthesis f)) (gram_eigenvalues_nonneg (synthesis f))
    (Nat.add_le_add_right (irreducible_card_le e he) 1)
  exact htail.trans (finite_distributive_covariance_tail f δ hmod)


/-- The nonuniform entropy certificate controls the actual covariance tail,
with the local reconstruction count retained for every lattice element. -/
theorem finite_distributive_covariance_nonuniform (f : L → E) (H : L → ℝ)
    (c : ℝ) (hc : 0 ≤ c)
    (hsub : ∀ x y : L, 0 ≤ H x + H y - H (x ⊓ y) - H (x ⊔ y))
    (hdefect : ∀ x y : L,
      ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ^ 2 ≤
        c * (H x + H y - H (x ⊓ y) - H (x ⊔ y))) :
    covarianceTail f (Fintype.card (Irreducibles L) + 1) ≤
      c * ∑ x : L, ((irreducibleCard x - 1 : ℕ) : ℝ) * (latticeModel H x - H x) := by
  let e := OrderIso.lowerSetSupIrred (α := L)
  let S := modelSpace (f ∘ e.symm)
  have hw (x : L) : latticeModel f x ∈ S :=
    lowerModel_mem_modelSpace (f ∘ e.symm) (e x)
  calc
    _ ≤ ∑ x, ‖f x - latticeModel f x‖ ^ 2 :=
      covariance_tail_le_error_of_mem f (latticeModel f) S _
        (modelSpace_finrank (f ∘ e.symm)) hw
    _ ≤ ∑ x : L, ((irreducibleCard x - 1 : ℕ) : ℝ) * c *
        (latticeModel H x - H x) := by
      apply sum_le_sum
      intro x _
      exact (finite_distributive_nonuniform f H c hc hsub hdefect x).2
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring

/-- The squared-defect formulation used directly by the quantum theorem. -/
theorem cut_lattice_covariance_tail_of_squared_defect {H : Type*} [Fintype H]
    (e : LatticeHom L (Finset H)) (he : Function.Injective e)
    (f : L → E) (η : ℝ)
    (hmod : ∀ x y : L, ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ^ 2 ≤ η) :
    covarianceTail f (Fintype.card H + 1) ≤
      η * ∑ x : L, (((irreducibleCard x - 1 : ℕ) : ℝ) ^ 2) := by
  have hη : 0 ≤ η := (sq_nonneg _).trans (hmod ⊥ ⊥)
  have hnorm (x y : L) : ‖f x + f y - f (x ⊓ y) - f (x ⊔ y)‖ ≤ Real.sqrt η := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hη]
    exact hmod x y
  have h := cut_lattice_covariance_tail e he f (Real.sqrt η) hnorm
  rwa [Real.sq_sqrt hη] at h

end LatticeCovariance

end
end EntropyFluctuation.CovarianceTail

end -- Palomar public export section
