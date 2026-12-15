module

public import EntropyFluctuation.ConditionalTracePairing
public import QICLean.Entropy.Relative.LiebTraceExponential
public import QICLean.Entropy.StrongSubadditivity.StrongSubadditivityPosDef

@[expose] public section

/-!
# Subnormalization of the exponential conditional reference

The proof uses the proved partial-trace data-processing inequality and the
proved unnormalized Klein inequality. No trace-exponential inequality is taken
as an extra assumption.

Put `T = exp(log ρ_AB + log ρ_BC - log ρ_B)` and `X = tr_C T`.
Data processing bounds `D(X ‖ 1_A ⊗ ρ_B)` by `D(T ‖ 1_A ⊗ ρ_BC)`.
The difference between these quantities is `-D(X ‖ ρ_AB)`, by the actual
finite-sum trace pairings. Klein then gives `tr T - 1 ≤ D(X ‖ ρ_AB) ≤ 0`.
-/

namespace EntropyFluctuation.ConditionalTraceMass

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
noncomputable section
variable {dA dB dC : ℕ}

theorem conditionalReference_posDef (ρ : MatABC dA dB dC) :
    (conditionalReference ρ).PosDef :=
  (conditionalLog_hermitian ρ).posDef_exp

@[simp] theorem log_conditionalReference (ρ : MatABC dA dB dC) :
    CFC.log (conditionalReference ρ) = conditionalLog ρ := by
  exact CFC.log_exp _ (conditionalLog_hermitian ρ).isSelfAdjoint

private theorem log_one_kronecker {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : Matrix β β ℂ} (hM : M.PosDef) :
    CFC.log ((1 : Matrix α α ℂ) ⊗ₖ M) = (1 : Matrix α α ℂ) ⊗ₖ CFC.log M := by
  rw [Matrix.log_kronecker Matrix.PosDef.one hM]
  simp

private theorem conditionalReference_trace_le_one_of_nonzero
    [NeZero dA] [NeZero dC] {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    (conditionalReference ρ).trace.re ≤ 1 := by
  let T := conditionalReference ρ
  let X := marginalAB T
  let S := liftBC (dA := dA) (marginalBC ρ)
  let Sbar := (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ marginalB ρ
  have hT : T.PosDef := conditionalReference_posDef ρ
  have hX : X.PosDef := marginalAB_posDef hT
  have hAB : (marginalAB ρ).PosDef := marginalAB_posDef hρ
  have hBC : (marginalBC ρ).PosDef := marginalBC_posDef hρ
  have hB : (marginalB ρ).PosDef := marginalB_posDef hρ
  have hS : S.PosDef := Matrix.PosDef.one.kronecker hBC
  have hDPI := SSAPosDef.quantumRelativeEntropy_traceC_le hT hS
  change quantumRelativeEntropy X (marginalAB S) ≤ quantumRelativeEntropy T S at hDPI
  have hSimage : marginalAB S = Sbar := marginalAB_liftBC ρ
  rw [hSimage] at hDPI
  have hKlein := re_trace_sub_re_trace_le_quantumRelativeEntropy hX hAB
  have hlogT : CFC.log T = conditionalLog ρ := log_conditionalReference ρ
  have hlogS : CFC.log S = liftBC (dA := dA) (CFC.log (marginalBC ρ)) :=
    log_one_kronecker hBC
  have hlogSbar : CFC.log Sbar =
      (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ CFC.log (marginalB ρ) :=
    log_one_kronecker hB
  have hpairA : (T * liftAB (CFC.log (marginalAB ρ))).trace =
      (X * CFC.log (marginalAB ρ)).trace := trace_mul_liftAB T _
  have hpairB : (T * liftB (dA := dA) (dC := dC) (CFC.log (marginalB ρ))).trace =
      (X * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ CFC.log (marginalB ρ))).trace := by
    rw [← liftAB_one_kronecker, trace_mul_liftAB]
  have hcancel : quantumRelativeEntropy T S - quantumRelativeEntropy X Sbar +
      quantumRelativeEntropy X (marginalAB ρ) = 0 := by
    simp only [quantumRelativeEntropy_eq_trace_mul_log_sub, hlogT, hlogS, hlogSbar]
    simp only [conditionalLog, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_add, Complex.sub_re, Complex.add_re]
    rw [hpairA, hpairB]
    ring
  have htrX : X.trace.re = T.trace.re := congrArg Complex.re (trace_marginalAB T)
  have htrAB : (marginalAB ρ).trace.re = 1 := by
    rw [trace_marginalAB, htrace]
    rfl
  rw [htrX, htrAB] at hKlein
  change T.trace.re ≤ 1
  linarith

/-- The exponential reference formed from the genuine tripartite marginals
has trace at most one. Every dependency is a proved matrix theorem; the only
hypotheses are faithfulness and unit trace of the input state. -/
theorem conditionalReference_trace_le_one {ρ : MatABC dA dB dC}
    (hρ : ρ.PosDef) (htrace : ρ.trace = 1) :
    (conditionalReference ρ).trace.re ≤ 1 := by
  by_cases hA : dA = 0
  · subst dA
    simp [Matrix.trace] at htrace
  by_cases hC : dC = 0
  · subst dC
    simp [Matrix.trace] at htrace
  let : NeZero dA := ⟨hA⟩
  let : NeZero dC := ⟨hC⟩
  exact conditionalReference_trace_le_one_of_nonzero hρ htrace

end
end EntropyFluctuation.ConditionalTraceMass

end -- Palomar public export section
