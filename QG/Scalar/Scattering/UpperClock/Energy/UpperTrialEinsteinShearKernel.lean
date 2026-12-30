import QG.Boson.SpinForm
import QG.Canonical.StrongFields

/-! The uncut Einstein cubic contracted in strong energy coordinates. -/

noncomputable section
open Filter MeasureTheory Metric Set

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol

private def strongWeight (k : Space3) : ℝ := 1 + ‖k‖ ^ 2

private theorem strongWeight_pos (k : Space3) : 0 < strongWeight k := by
  unfold strongWeight
  positivity

/-- The inverse radius together with the strong weight on the smaller input. -/
def trialShearLegWeight (k : Space3) : ℝ := (‖k‖ * strongWeight k)⁻¹

theorem trialShearLegWeight_measurable : Measurable trialShearLegWeight := by
  unfold trialShearLegWeight strongWeight
  fun_prop

theorem trialShearLegWeight_nonneg (k : Space3) : 0 ≤ trialShearLegWeight k :=
  inv_nonneg.mpr (mul_nonneg (norm_nonneg _) (strongWeight_pos _).le)

theorem trialShearLegWeight_memLp : MemLp trialShearLegWeight 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm trialShearLegWeight_measurable.aestronglyMeasurable).2
  simp_rw [Real.norm_of_nonneg (trialShearLegWeight_nonneg _)]
  rw [← integrableOn_univ, ← Set.union_compl_self (ball (0 : Space3) 1), integrableOn_union]
  constructor
  · apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
      (by norm_num [Space3]) (by norm_num)
    · refine Eventually.of_forall fun k => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (norm_nonneg _),
        Real.rpow_ofNat, one_mul]
      by_cases hk : k = 0
      · subst k
        simp [trialShearLegWeight]
      have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
      have hB : 1 ≤ strongWeight k := by
        unfold strongWeight
        linarith [sq_nonneg ‖k‖]
      have hle : trialShearLegWeight k ≤ ‖k‖⁻¹ :=
        inv_anti₀ hr (le_mul_of_one_le_right hr.le hB)
      simpa only [inv_pow] using pow_le_pow_left₀ (trialShearLegWeight_nonneg k) hle 2
    · exact (trialShearLegWeight_measurable.pow_const 2).aestronglyMeasurable
  · have hdecay := integrable_rpow_neg_one_add_norm_sq (E := Space3)
      (μ := volume) (r := 4) (by norm_num [Space3])
    refine hdecay.integrableOn.mono' (trialShearLegWeight_measurable.pow_const 2).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_ball.compl).mpr (Eventually.of_forall fun k hk => ?_)
    have hr : 1 ≤ ‖k‖ := le_of_not_gt fun h => hk (by simpa using h)
    have hle : trialShearLegWeight k ≤ (strongWeight k)⁻¹ :=
      inv_anti₀ (strongWeight_pos k) (le_mul_of_one_le_left (strongWeight_pos k).le hr)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpow := pow_le_pow_left₀ (trialShearLegWeight_nonneg k) hle 2
    rw [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_ofNat]
    simpa only [strongWeight, inv_pow] using hpow

private theorem strongWeight_triangle {x y z : Space3} (hz : ‖z‖ ≤ ‖x‖ + ‖y‖)
    (h : ‖x‖ ≤ ‖y‖) : strongWeight z ≤ 4 * strongWeight y := by
  have hs : ‖z‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  unfold strongWeight
  nlinarith

private theorem strongShearRatio_le {x y z : Space3} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) (h : ‖x‖ ≤ ‖y‖) :
    (‖x‖ + ‖y‖ + ‖z‖) * strongWeight z /
        ((‖x‖ * ‖y‖) * (strongWeight x * strongWeight y)) ≤
      16 * trialShearLegWeight x := by
  have hsum : ‖x‖ + ‖y‖ + ‖z‖ ≤ 4 * ‖y‖ := by linarith
  have hp : 0 < (‖x‖ * ‖y‖) * (strongWeight x * strongWeight y) :=
    mul_pos (mul_pos hx hy) (mul_pos (strongWeight_pos _) (strongWeight_pos _))
  have hle := mul_le_mul hsum (strongWeight_triangle hz h)
    (strongWeight_pos z).le (by positivity : 0 ≤ 4 * ‖y‖)
  apply (div_le_iff₀ hp).mpr
  refine hle.trans_eq ?_
  unfold trialShearLegWeight
  field_simp [hx.ne', (strongWeight_pos x).ne']; ring

private def shearShell : Set (Shell 3) :=
  {k | k 0 + k 1 + k 2 = 0 ∧ ∀ i, k i ≠ 0}

private theorem shearShell_measurable : MeasurableSet shearShell := by
  have hn (i : Fin 3) : MeasurableSet {k : Shell 3 | k i ≠ 0} :=
    ((measurableSet_singleton (0 : Space3)).preimage (measurable_pi_apply i)).compl
  have hm : MeasurableSet {k : Shell 3 | ∀ i, k i ≠ 0} := by
    convert MeasurableSet.iInter hn using 1
    ext k
    simp
  exact ((measurableSet_singleton (0 : Space3)).preimage
    (by fun_prop : Measurable (fun k : Shell 3 => k 0 + k 1 + k 2))).inter hm

/-- One output radius converts the Hamiltonian contraction to energy
variables. Both input strong weights are divided out before contraction. -/
def trialStrongShearSymbol (T : Shell 3 → Spins 3 → ℂ) (k : Shell 3) (a : Spins 3) : ℂ :=
  shearShell.indicator (fun q => (↑(‖q 2‖ * strongWeight (q 2) /
    (strongWeight (q 0) * strongWeight (q 1))) : ℂ) * T q a) k

theorem trialStrongShearSymbol_measurable {T : Shell 3 → Spins 3 → ℂ}
    (hT : ∀ a, Measurable (fun k => T k a)) (a : Spins 3) :
    Measurable (fun k => trialStrongShearSymbol T k a) := by
  unfold trialStrongShearSymbol strongWeight
  exact (Measurable.mul (by fun_prop) (hT a)).indicator shearShell_measurable

theorem trialStrongShearSymbol_bound {T : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ k, (∀ i, k i ≠ 0) → ∀ a, ‖T k a‖ ≤ C * (∑ i, ‖k i‖) / ∏ i, ‖k i‖)
    (k : Shell 3) (a : Spins 3) :
    ‖trialStrongShearSymbol T k a‖ ≤ 16 * C *
      (if ‖k 0‖ ≤ ‖k 1‖ then trialShearLegWeight (k 0) else trialShearLegWeight (k 1)) := by
  by_cases hk : k ∈ shearShell
  · have hr (i : Fin 3) : 0 < ‖k i‖ := norm_pos_iff.mpr (hk.2 i)
    have hz_eq : k 2 = -(k 0 + k 1) := eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hk.1)
    have hz : ‖k 2‖ ≤ ‖k 0‖ + ‖k 1‖ := by rw [hz_eq, norm_neg]; exact norm_add_le _ _
    have hscale : 0 ≤ ‖k 2‖ * strongWeight (k 2) /
        (strongWeight (k 0) * strongWeight (k 1)) :=
      div_nonneg (mul_nonneg (norm_nonneg _) (strongWeight_pos _).le)
        (mul_nonneg (strongWeight_pos _).le (strongWeight_pos _).le)
    rw [trialStrongShearSymbol, indicator_of_mem hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hscale]
    refine (mul_le_mul_of_nonneg_left (hT k hk.2 a) hscale).trans ?_
    rw [Fin.sum_univ_three, Fin.prod_univ_three]
    have he : ‖k 2‖ * strongWeight (k 2) / (strongWeight (k 0) * strongWeight (k 1)) *
          (C * (‖k 0‖ + ‖k 1‖ + ‖k 2‖) / (‖k 0‖ * ‖k 1‖ * ‖k 2‖)) =
        C * ((‖k 0‖ + ‖k 1‖ + ‖k 2‖) * strongWeight (k 2) /
          ((‖k 0‖ * ‖k 1‖) * (strongWeight (k 0) * strongWeight (k 1)))) := by
      field_simp [(hr 2).ne']
    rw [he, mul_comm 16 C, mul_assoc C 16]
    apply mul_le_mul_of_nonneg_left _ hC
    split_ifs with h
    · exact strongShearRatio_le (hr 0) (hr 1) hz h
    · simpa only [add_comm ‖k 1‖ ‖k 0‖, mul_comm ‖k 1‖ ‖k 0‖,
        mul_comm (strongWeight (k 1)) (strongWeight (k 0))] using
        strongShearRatio_le (hr 1) (hr 0) (by rwa [add_comm]) (le_of_not_ge h)
  · rw [trialStrongShearSymbol, indicator_of_notMem hk, norm_zero]
    apply mul_nonneg (mul_nonneg (by norm_num) hC)
    split_ifs <;> exact trialShearLegWeight_nonneg _

end QG.Scalar.Scattering
