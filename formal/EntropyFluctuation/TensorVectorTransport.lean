module

public import EntropyFluctuation.SubsystemGeometry
public import EntropyFluctuation.ReindexGeometry
public import EntropyFluctuation.TensorSubsystems

@[expose] public section

/-! Invariance of actual information vectors under coherent basis changes. -/
namespace EntropyFluctuation.Quantum
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

def hsReindex (u : m ≃ n) (v : EuclideanSpace ℂ (n × n)) :
    EuclideanSpace ℂ (m × m) := WithLp.toLp 2 (fun ij => v (u ij.1, u ij.2))

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
@[simp] theorem hsReindex_add (u : m ≃ n) (v w : EuclideanSpace ℂ (n × n)) :
    hsReindex u (v+w) = hsReindex u v + hsReindex u w := rfl
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
@[simp] theorem hsReindex_sub (u : m ≃ n) (v w : EuclideanSpace ℂ (n × n)) :
    hsReindex u (v-w) = hsReindex u v - hsReindex u w := rfl
omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
@[simp] theorem hsReindex_hsVector (u : m ≃ n) (M : Matrix n n ℂ) :
    hsReindex u (hsVector M) = hsVector (M.submatrix u u) := rfl

omit [DecidableEq n] [DecidableEq m] in
theorem hsReindex_norm (u : m ≃ n) (v : EuclideanSpace ℂ (n × n)) :
    ‖hsReindex u v‖ = ‖v‖ := by
  change ‖hsVector (Matrix.submatrix (fun i j => v (i,j)) u u)‖ =
    ‖hsVector (fun i j => v (i,j))‖
  exact hsVector_reindex_norm u _

theorem selfInformationVector_reindex (u : m ≃ n) {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) :
    selfInformationVector (ρ.submatrix u u) = hsReindex u (selfInformationVector ρ) := by
  unfold selfInformationVector
  rw [entropy_reindex u hρ.isHermitian, centeredSelfInformation_reindex u hρ.isHermitian,
    sqrt_reindex u hρ, Matrix.submatrix_mul_equiv]
  rfl

end
end EntropyFluctuation.Quantum

namespace EntropyFluctuation.EntropyGradient
open Matrix Finset TensorSubsystems
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {n a b c d : Type*}
  [Fintype n] [Fintype a] [Fintype b] [Fintype c] [Fintype d]
  [DecidableEq n] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq d]

theorem subsystemInformationVector_change_factors (e : n ≃ a × b)
    (f : a ≃ c) (g : b ≃ d) {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    subsystemInformationVector (e.trans (f.prodCongr g)) ρ =
      subsystemInformationVector e ρ := by
  unfold subsystemInformationVector
  rw [reduce_change_factors, Quantum.entropy_reindex f.symm (reduce_hermitian e hρ),
    Quantum.centeredSelfInformation_reindex f.symm (reduce_hermitian e hρ),
    embed_change_factors]
  congr 2
  ext i j
  simp

section Ambient
variable {m : Type*} [Fintype m] [DecidableEq m]

theorem subsystemInformationVector_reindex (u : m ≃ n) (e : n ≃ a × b)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    subsystemInformationVector (u.trans e) (ρ.submatrix u u) =
      Quantum.hsReindex u (subsystemInformationVector e ρ) := by
  have hr : reduce (u.trans e) (ρ.submatrix u u) = reduce e ρ := by
    rw [reduce_reindex]
    congr 1
    ext i <;> simp
  unfold subsystemInformationVector
  rw [hr, ← embed_reindex, Quantum.sqrt_reindex u hρ, Matrix.submatrix_mul_equiv]
  rfl

/-- Transport through an explicitly proved factorization coherence. -/
theorem subsystemInformationVector_transport (u : m ≃ n)
    (e : m ≃ a × b) (e' : n ≃ c × d) (f : a ≃ c) (g : b ≃ d)
    (hc : u.trans e' = e.trans (f.prodCongr g))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    subsystemInformationVector e (ρ.submatrix u u) =
      Quantum.hsReindex u (subsystemInformationVector e' ρ) := by
  rw [← subsystemInformationVector_change_factors e f g (hρ.submatrix u).isHermitian,
    ← hc, subsystemInformationVector_reindex u e' hρ]

omit [Fintype n] [DecidableEq n] [DecidableEq b] [DecidableEq d] [Fintype m] [DecidableEq m] in
theorem subsystem_entropy_transport (u : m ≃ n)
    (e : m ≃ a × b) (e' : n ≃ c × d) (f : a ≃ c) (g : b ≃ d)
    (hc : u.trans e' = e.trans (f.prodCongr g))
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    -(reduce e (ρ.submatrix u u) * CFC.log (reduce e (ρ.submatrix u u))).trace.re =
      -(reduce e' ρ * CFC.log (reduce e' ρ)).trace.re := by
  have he := Quantum.entropy_reindex f.symm (reduce_hermitian e (hρ.submatrix u))
  rw [← reduce_change_factors e f g, ← hc, reduce_reindex] at he
  have heq : u.symm.trans (u.trans e') = e' := by ext i <;> simp
  rw [heq] at he
  exact he.symm

end Ambient
end
end EntropyFluctuation.EntropyGradient

end -- Palomar public export section
