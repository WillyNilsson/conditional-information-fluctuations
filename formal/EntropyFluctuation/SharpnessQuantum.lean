module

public import EntropyFluctuation.SharpnessSpectrum
public import EntropyFluctuation.SharpnessMoments
public import EntropyFluctuation.ConditionalBounds
public import EntropyFluctuation.EigenvalueBounds

@[expose] public section

namespace EntropyFluctuation.Sharpness
open Matrix Finset ConditionalTraceMass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker Topology
noncomputable section

theorem marginal_pos {k : ℕ} (r : ℝ) (hr : 0 < r) (i : Option (Fin k)) :
    0 < marginal r i := by
  apply Finset.sum_pos
  · intro j _
    exact probability_pos r hr i j
  · exact Finset.univ_nonempty

theorem log_likelihood {k : ℕ} (r : ℝ) (hr : 0 < r) (i j : Option (Fin k)) :
    Real.log (likelihood r i j) = Real.log (probability r i j) -
      (Real.log (marginal r i) + Real.log (marginal r j)) := by
  rw [likelihood, Real.log_div (ne_of_gt (probability_pos r hr i j))
    (ne_of_gt (mul_pos (marginal_pos r hr i) (marginal_pos r hr j))),
    Real.log_mul (ne_of_gt (marginal_pos r hr i)) (ne_of_gt (marginal_pos r hr j))]

theorem state_informationOperator (r : ℝ) (k : ℕ) (hr : 0 < r) :
    informationOperator (state r k) = diagonal (fun z =>
      (Real.log (likelihood r (finSuccEquiv k z.1) (finSuccEquiv k z.2.2)) : ℂ)) := by
  rw [informationOperator, state_conditionalLog r k hr]
  unfold state
  rw [log_real_diagonal, diagonal_sub]
  apply congrArg diagonal
  ext z
  rw [log_likelihood r hr]
  unfold finProbability finMarginal
  exact (Complex.ofReal_sub _ _).symm

theorem state_information (r : ℝ) (k : ℕ) (hr : 0 < r) :
    conditionalInformation (state r k) = information r k := by
  rw [conditionalInformation, state_informationOperator r k hr]
  simp only [state, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  unfold finProbability information
  exact fin_double_sum_transfer (M := ℝ) k
    (fun i j => probability r i j * Real.log (likelihood r i j))

theorem state_secondMoment (r : ℝ) (k : ℕ) (hr : 0 < r) :
    conditionalSecondMoment (state r k) = secondMoment r k := by
  rw [conditionalSecondMoment, state_informationOperator r k hr]
  simp only [state, diagonal_pow, diagonal_mul_diagonal, trace_diagonal, Pi.pow_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re]
  unfold finProbability secondMoment
  exact fin_double_sum_transfer (M := ℝ) k
    (fun i j => probability r i j * (Real.log (likelihood r i j))^2)

theorem state_variance (r : ℝ) (k : ℕ) (hr : 0 < r) :
    conditionalVariance (state r k) = variance r k := by
  rw [conditionalVariance, state_secondMoment r k hr, state_information r k hr,
    variance_eq r k hr]

theorem state_rpow (r : ℝ) (k : ℕ) (hr : 0 < r) (s : ℝ) :
    (state r k)^s = diagonal (fun z =>
      (Real.exp (s * Real.log (finProbability r k z.1 z.2.2)) : ℂ)) := by
  have he := CFC.exp_log (state r k) (state_posDef r k hr).isStrictlyPositive
  calc
    _ = (NormedSpace.exp (CFC.log (state r k)))^s := congrArg (fun M => M^s) he.symm
    _ = cfc (fun x : ℝ => Real.exp (s*x)) (CFC.log (state r k)) :=
      Quantum.gibbs_rpow (show (CFC.log (state r k)).IsHermitian from IsSelfAdjoint.log.isHermitian) s
    _ = _ := by
      unfold state
      rw [log_real_diagonal, cfc_real_diagonal]

theorem state_reference_rpow (r : ℝ) (k : ℕ) (hr : 0 < r) (s : ℝ) :
    (conditionalReference (state r k))^s = diagonal (fun z =>
      (Real.exp (s * (Real.log (finMarginal r k z.1) +
        Real.log (finMarginal r k z.2.2))) : ℂ)) := by
  unfold conditionalReference
  rw [Quantum.gibbs_rpow (conditionalLog_hermitian (state r k)) s,
    state_conditionalLog r k hr, cfc_real_diagonal]

theorem state_positiveMoment (r : ℝ) (k : ℕ) (hr : 0 < r) (t : ℝ) :
    ((state r k)^(1+t) * (conditionalReference (state r k))^(-t)).trace.re =
      positiveMoment r k t := by
  rw [state_rpow r k hr, state_reference_rpow r k hr]
  simp only [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, Fintype.sum_prod_type, Fin.sum_univ_one]
  have he (i j : Fin (k+1)) :
      Real.exp ((1+t)*Real.log (finProbability r k i j)) *
        Real.exp (-t*(Real.log (finMarginal r k i)+Real.log (finMarginal r k j))) =
      finProbability r k i j * Real.exp (t*Real.log
        (likelihood r (finSuccEquiv k i) (finSuccEquiv k j))) := by
    have hp : 0 < finProbability r k i j :=
      probability_pos r hr (finSuccEquiv k i) (finSuccEquiv k j)
    calc
      _ = Real.exp (Real.log (finProbability r k i j) + t*Real.log
          (likelihood r (finSuccEquiv k i) (finSuccEquiv k j))) := by
        rw [← Real.exp_add, log_likelihood r hr]
        congr 1
        unfold finProbability finMarginal
        ring
      _ = _ := by rw [Real.exp_add, Real.exp_log hp]
  simp_rw [he]
  unfold finProbability positiveMoment
  exact fin_double_sum_transfer (M := ℝ) k
    (fun i j => probability r i j * Real.exp (t*Real.log (likelihood r i j)))

/-- Full quantum sharpness: every smaller constant fails on an actual
faithful trace-one density matrix with exactly the specified width. -/
theorem exists_quantum_secondMoment_violation (b c : ℝ) (hb : 0 < b)
    (hc : c < Scalar.coefficient (2*b)) :
    ∃ k : ℕ, ∃ ρ : MatABC (k+1) 1 (k+1), ∃ hρ : ρ.PosDef,
      ρ.trace = 1 ∧ Quantum.logConditionWidth hρ = b ∧
      c * conditionalInformation ρ < conditionalSecondMoment ρ := by
  have hr : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
  obtain ⟨k,hk,hv⟩ := exists_secondMoment_violation (Real.exp b) c hr
    (by simpa only [Real.log_exp] using hc)
  let hρ := state_posDef (Real.exp b) k (Real.exp_pos b)
  refine ⟨k,state (Real.exp b) k,hρ,state_trace _ _ (Real.exp_pos b),?_,?_⟩
  · simpa only [Real.log_exp] using state_logConditionWidth (Real.exp b) k hr.le hk
  · simpa only [state_information _ _ (Real.exp_pos b),
      state_secondMoment _ _ (Real.exp_pos b)] using hv

theorem exists_quantum_variance_violation (b c : ℝ) (hb : 0 < b)
    (hc : c < Scalar.coefficient (2*b)) :
    ∃ k : ℕ, ∃ ρ : MatABC (k+1) 1 (k+1), ∃ hρ : ρ.PosDef,
      ρ.trace = 1 ∧ Quantum.logConditionWidth hρ = b ∧
      c * conditionalInformation ρ < conditionalVariance ρ := by
  have hr : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
  obtain ⟨k,hk,hv⟩ := exists_variance_violation (Real.exp b) c hr
    (by simpa only [Real.log_exp] using hc)
  let hρ := state_posDef (Real.exp b) k (Real.exp_pos b)
  refine ⟨k,state (Real.exp b) k,hρ,state_trace _ _ (Real.exp_pos b),?_,?_⟩
  · simpa only [Real.log_exp] using state_logConditionWidth (Real.exp b) k hr.le hk
  · simpa only [state_information _ _ (Real.exp_pos b),
      state_variance _ _ (Real.exp_pos b)] using hv

theorem exists_quantum_positiveMoment_violation (b t c : ℝ) (hb : 0 < b)
    (hc : c < Scalar.exponentialCoefficient t (2*b)) :
    ∃ k : ℕ, ∃ ρ : MatABC (k+1) 1 (k+1), ∃ hρ : ρ.PosDef,
      ρ.trace = 1 ∧ Quantum.logConditionWidth hρ = b ∧
      1 + c * conditionalInformation ρ <
        (ρ^(1+t) * (conditionalReference ρ)^(-t)).trace.re := by
  have hr : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
  obtain ⟨k,hk,hv⟩ := exists_positiveMoment_violation (Real.exp b) t c hr
    (by simpa only [Real.log_exp] using hc)
  let hρ := state_posDef (Real.exp b) k (Real.exp_pos b)
  refine ⟨k,state (Real.exp b) k,hρ,state_trace _ _ (Real.exp_pos b),?_,?_⟩
  · simpa only [Real.log_exp] using state_logConditionWidth (Real.exp b) k hr.le hk
  · simpa only [state_information _ _ (Real.exp_pos b),
      state_positiveMoment _ _ (Real.exp_pos b)] using hv

end
end EntropyFluctuation.Sharpness

end -- Palomar public export section
