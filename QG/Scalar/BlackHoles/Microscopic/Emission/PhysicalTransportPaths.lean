import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVarianceQuadrature

/-! Original-path square deviations and an all-source drift cap. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalProjectedTransport

open QG.Scalar.Evaporation AutonomousScoreLimit AutonomousScoreTransport AutonomousMomentTransport
open AutonomousMomentBudget TerminalWalkScore
open MainMassReference MainMassFlight PhysicalThird PhysicalScoreCovariance OffMainThird MainPrefix
open private flight_reference_mem from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalScoreCovariance
open private words mem_words sum_words_one levelAt_stationary expectation_const sourceLevel
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private expectation_mono_paths expectation_add from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
open private transitionMean_abs_le surprisal_nonneg expectation_mul from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private support_le_exp eventExpectation_le from QG.Scalar.BlackHoles.Microscopic.Emission.OffMainThird
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private theorem drift_entropy_le_log_support (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d) :
    |drift g m 1| ≤ Real.log (wordSupportCard g m) := by
  let I := words g m
  let p := transition g m
  let N := (I.card : ℝ)
  have hsum : ∑ w ∈ I, p w = 1 := sum_words_one g hm
  have hpos (w : IdleLaw.Word) (hw : w ∈ I) : 0 < p w := (mem_words g hm w).mp hw
  have hI : I.Nonempty := by
    by_contra! h
    simp only [h, Finset.sum_empty, zero_ne_one] at hsum
  have hN : 0 < N := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hn (w : IdleLaw.Word) (hw : w ∈ I) :
      p w * (-Real.log (p w) - Real.log N) ≤ 1 / N - p w := by
    have hp := hpos w hw
    have hv := Real.log_le_sub_one_of_pos (show 0 < (p w * N)⁻¹ by positivity)
    rw [Real.log_inv, Real.log_mul hp.ne' hN.ne'] at hv
    have he := mul_le_mul_of_nonneg_left hv hp.le
    convert he using 1
    · ring
    · field_simp [hp.ne', hN.ne']
  have hsum' := Finset.sum_le_sum (s := I) (fun w hw => hn w hw)
  have hnonneg : 0 ≤ drift g m 1 := by
    unfold drift
    simp only [transitionMean, smul_eq_mul, increment, Fin.isValue, one_ne_zero, ite_false]
    exact Finset.sum_nonneg fun w hw => mul_nonneg (hpos w hw).le (surprisal_nonneg g hm hw)
  change |drift g m 1| ≤ Real.log N
  rw [abs_of_nonneg hnonneg]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_const,
    nsmul_eq_mul, show (I.card : ℝ) = N from rfl, mul_div_cancel₀ _ hN.ne', sub_self] at hsum'
  apply sub_nonpos.mp
  simpa only [drift, increment, Fin.isValue, one_ne_zero, ite_false, transitionMean, smul_eq_mul] using hsum'

/-- A uniform all-level polynomial bound for the true mass and surprisal
means. No lower bound on the positive word probabilities is needed. -/
theorem fluctuationDrift_le_massPower (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d)
    {K : ℝ} (hK : 0 ≤ K) (hcard : (d.list.card : ℝ) ≤ K)
    (hM : 1 ≤ s.2.1) (hL : 1 ≤ length₂ s) (hLM : length₂ s ≤ s.2.1)
    (hmass : IdleLaw.mass s m ≤ 2 * s.2.1) (i : Fin 2) :
    |fluctuationDrift g s.2.1 m i| ≤ (4 * (K + 1)) * s.2.1 ^ 6 := by
  let M := s.2.1
  let L := length₂ s
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hMp hLp)
  have hidx : (m : ℝ) ≤ M ^ 3 := by
    have hx : (m : ℝ) * (2 * Real.pi / (M * L)) ≤ 2 * M := hmass
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hMp hLp)] at hx
    have hπ : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have hmπ := mul_le_mul_of_nonneg_left hπ (show 0 ≤ (m : ℝ) from Nat.cast_nonneg _)
    have hlift : (m : ℝ) ≤ M ^ 2 * L := by nlinarith only [hx, hmπ]
    exact hlift.trans (by rw [pow_succ M 2]; gcongr)
  have hbase : (m : ℝ) + 1 ≤ 2 * M ^ 3 := by linarith only [hidx, one_le_pow₀ hM (n := 3)]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> decide) with rfl | rfl
  · change |drift g m 0| ≤ _
    have hb : |drift g m 0| ≤ 2 * M := by
      refine (transitionMean_abs_le _ _ _).trans ?_
      have hsum := sum_words_one g hm
      unfold transitionMean
      simp only [smul_eq_mul]
      calc
        _ ≤ ∑ w ∈ words g m, transition g m w * (2 * M) := by
          apply Finset.sum_le_sum
          intro w hw
          apply mul_le_mul_of_nonneg_left _ (transition_nonneg _ _ _)
          change |-(index w : ℝ) * spacing s| ≤ 2 * M
          rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stationaryTransition_charge
            ((mem_words g hm w).mp hw)).1) hs.le).trans hmass
        _ = 2 * M := by rw [← Finset.sum_mul, hsum, one_mul]
    refine hb.trans ?_
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by decide : 6 ≠ 0)) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hK]) (by positivity))
  · change |drift g m 1 / M| ≤ _
    have hc := support_le_exp g hm hcard
    have hN : 0 < (wordSupportCard g m : ℝ) := by
      by_contra! hn
      have hz : (words g m).card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn)
      have hsum := sum_words_one g hm
      rw [Finset.card_eq_zero.mp hz, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hb : |drift g m 1| ≤ (K + 1) * ((m : ℝ) + 1) ^ 2 :=
      (drift_entropy_le_log_support g hm).trans ((Real.log_le_iff_le_exp hN).mpr hc)
    rw [abs_div, abs_of_pos hMp]
    calc
      _ ≤ |drift g m 1| := div_le_self (abs_nonneg _) hM
      _ ≤ _ := hb.trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase 2) (by positivity)).trans_eq (by ring))

/-- Full-path quadratic source deviation and compact exit, charged on
the same original walk event as the uniform prefix deviation. -/
theorem flight_massSquareSum_and_exit_le (W : Cut F) {modes : Finset ModeIndex}
    {ρ rmax a H x K Y E margin Dcap δ ε : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) (hδmargin : δ ≤ margin)
    (hε : 0 ≤ ε) (fit : FlightFit W modes ρ rmax a H x K Y E margin Dcap)
    (hdev : eventMass W.gates W.steps W.initial
      (deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ) ≤ ENNReal.ofReal ε) :
    massSquareSum W.domain W.gates W.radius W.reference W.steps W.initial ≤ (W.steps : ℝ) * (δ ^ 2 + 4 * ε) ∧
    compactExitMass W.domain W.gates W.radius (Icc W.mesh.x₀ 2) W.steps W.initial ≤ ε := by
  let bad := deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) δ
  have hb := eventExpectation_le W bad hε hdev
  have hM := fit.radius_eq ▸ W.radius_pos
  have hmargin : 0 ≤ margin := hδ.trans hδmargin
  refine ⟨?_, (flight_massAbsSum_and_exit_le W hx hδ hδmargin hε fit hdev).2⟩
  have hpoint (j : ℕ) (hj : j < W.steps) (w : WordPath W.steps)
      (hw : 0 < pathWeight W.gates W.steps W.initial w) :
      (scaledLevel W.setting W.radius (sourceLevel W.initial j w) - W.reference j 0) ^ 2 ≤
        δ ^ 2 + 4 * (if bad w then 1 else 0) := by
    rw [sourceLevel, dite_eq_left hj, ← sq_abs]
    by_cases hbad : bad w
    · rw [ite_eq_left hbad, mul_one]
      have hl := (levelAt_stationary W.domain W.gates W.initial_mem hj.le hw).2
      have hup := (mass_mono W.domain.spacing_pos.le hl).trans fit.entry_upper
      have hp : scaledLevel W.setting W.radius (levelAt W.initial hj.le w) ∈ Icc (0 : ℝ) 2 := by
        simp only [scaledLevel, fit.radius_eq]
        exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) W.domain.spacing_pos.le) hM.le,
          (div_le_iff₀ hM).mpr hup⟩
      have href := flight_reference_mem W fit j hj.le
      have habs : |scaledLevel W.setting W.radius (levelAt W.initial hj.le w) - W.reference j 0| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith only [hp.1, href.2], by linarith only [hp.2, href.1, fit.main_lower, hx, hmargin]⟩
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans (by linarith only [sq_nonneg δ])
    · rw [ite_eq_right hbad, mul_zero, add_zero]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      by_contra! h
      apply hbad
      refine ⟨j, hj.le, ?_⟩
      simpa only [scaledLevel, fit.radius_eq, IdleLaw.mass, abs_sub_comm] using h
  unfold massSquareSum
  calc
    _ ≤ ∑ j ∈ Finset.range W.steps, expectation W.domain W.gates W.steps W.initial
        (fun w => δ ^ 2 + 4 * (if bad w then 1 else 0)) :=
      Finset.sum_le_sum fun j hj => expectation_mono_paths W.domain W.gates W.initial_mem
        (hpoint j (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        expectation_add, expectation_const W.domain W.gates _ _ W.initial_mem, expectation_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (Nat.cast_nonneg _)

end QG.Scalar.Microscopic.PhysicalProjectedTransport
