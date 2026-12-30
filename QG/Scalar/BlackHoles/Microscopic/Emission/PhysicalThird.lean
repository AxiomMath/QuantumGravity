import QG.Scalar.BlackHoles.Microscopic.Emission.OffMainThird
import QG.Scalar.BlackHoles.Microscopic.Emission.MainTerminalCapacityRemainder

/-! The third characteristic-function remainder of the original physical Cut. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalThird

open QG.Scalar.Evaporation
open AutonomousMomentTransport AutonomousMomentBudget AutonomousScoreTransport TerminalWalkScore
open MainProjectedThird OffMainThird MainPrefix MainMassReference MainMassFlight MainMassDrift
open MainMassTruncation
open AutonomousScoreLimit (Cut)
open private words mem_words sourceLevel levelAt_stationary sum_words_one
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private transitionMean_mul from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached
open private centeredThird_le_rawThird scale_third mainThird_le from QG.Scalar.BlackHoles.Microscopic.Emission.MainProjectedThird

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

private def debitRow (a : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then a else 0
private def entropyRow (b : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then 0 else b

private theorem debitThird_le (g : Gates F d) {m : ℕ} (hm : main d m)
    (hM : 0 < s.2.1) (hlog : 2 ≤ Real.log s.2.1) (hs : 0 ≤ spacing s)
    {B D q : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hq : |q| ≤ D)
    (htail : upperDebitProbability g m s.2.1 (B * length₂ s) ≤
      ENNReal.ofReal (11 * Real.exp (-4 * length₂ s))) :
    transitionMean g m (fun w =>
      |projectedInnovation g (debitRow (s.2.1 * q)) m w| ^ 3) ≤
      8 * ((D * B) ^ 3 + 88 * D ^ 3) * length₂ s ^ 3 := by
  let M := s.2.1
  let L := length₂ s
  let bad (w : IdleLaw.Word) := B * L < scaledDebit s M w
  let η := 11 * Real.exp (-4 * L)
  have hη : 0 ≤ η := by unfold η; positivity
  have hstat : m ∈ stationaryUsed d := Or.inr (Or.inl hm)
  have hlog₁ : 1 ≤ Real.log M := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hlog₁
  have hpoll : transitionMean g m (fun w => if bad w then (1 : ℝ) else 0) ≤ η := by
    apply (ENNReal.ofReal_le_ofReal_iff hη).mp
    unfold transitionMean
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => by
      simp only [smul_eq_mul]
      split_ifs <;> simp [transition_nonneg])]
    refine (Finset.sum_le_sum (g := fun w =>
      upperDebitIndicator s M (B * L) w * ENNReal.ofReal (transition g m w))
      fun w _ => ?_).trans ((ENNReal.sum_le_tsum _).trans htail)
    unfold upperDebitIndicator
    simp only [smul_eq_mul, bad]
    split_ifs <;> simp
  let X := rawProjection s (debitRow (M * q)) (transition g m)
  have hraw (w : IdleLaw.Word) : |X w| = |q| * scaledDebit s M w := by
    have hval : X w = -(q * scaledDebit s M w) := by
      unfold X rawProjection debitRow scaledDebit IdleLaw.mass
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, zero_mul, add_zero]
      ring
    have hnonneg : 0 ≤ scaledDebit s M w :=
      mul_nonneg hM.le (mul_nonneg (Nat.cast_nonneg _) hs)
    rw [hval, abs_neg, abs_mul, abs_of_nonneg hnonneg]
  have hpoint (w : IdleLaw.Word) (hw : w ∈ words g m) :
      |X w| ^ 3 ≤ (D * (B * L)) ^ 3 + (D * (2 * M ^ 2)) ^ 3 * (if bad w then 1 else 0) := by
    have hcharge := (stationaryTransition_charge ((mem_words g hstat w).mp hw)).1
    have hdebit : scaledDebit s M w ≤ 2 * M ^ 2 := calc
      _ ≤ M * IdleLaw.mass s m := mul_le_mul_of_nonneg_left (mass_mono hs hcharge) hM.le
      _ ≤ M * (2 * M) := mul_le_mul_of_nonneg_left hm.2 hM.le
      _ = _ := by ring
    have hdebit₀ : 0 ≤ scaledDebit s M w := mul_nonneg hM.le (mul_nonneg (Nat.cast_nonneg _) hs)
    rw [hraw]
    by_cases hwbad : bad w
    · rw [ite_eq_left hwbad, mul_one]
      exact (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hdebit₀)
        (mul_le_mul hq hdebit hdebit₀ hD) 3).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right hwbad, mul_zero, add_zero]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hdebit₀)
        (mul_le_mul hq (le_of_not_gt hwbad) hdebit₀ hD) 3
  have hbadPay : (D * (2 * M ^ 2)) ^ 3 * η ≤ 88 * D ^ 3 := by
    have hpow : M ^ (6 : ℕ) * Real.exp (-4 * L) ≤ 1 := by
      rw [← Real.exp_log (show 0 < M from hM), ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      change (6 : ℝ) * Real.log M + -4 * (Real.log M) ^ 2 ≤ 0
      nlinarith only [mul_nonneg (show 0 ≤ Real.log M by linarith)
        (show 0 ≤ Real.log M - 2 by linarith), (show 0 ≤ Real.log M by linarith)]
    calc
      _ = 88 * D ^ 3 * (M ^ 6 * Real.exp (-4 * L)) := by unfold η; ring
      _ ≤ 88 * D ^ 3 * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hsum : transitionMean g m (fun w => |X w| ^ 3) ≤ (D * (B * L)) ^ 3 + 88 * D ^ 3 := calc
    _ ≤ (D * (B * L)) ^ 3 + (D * (2 * M ^ 2)) ^ 3 *
        transitionMean g m (fun w => if bad w then (1 : ℝ) else 0) := by
      unfold transitionMean
      simp only [smul_eq_mul, Finset.mul_sum]
      calc
        _ ≤ ∑ w ∈ words g m, transition g m w *
            ((D * (B * L)) ^ 3 + (D * (2 * M ^ 2)) ^ 3 * (if bad w then 1 else 0)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hpoint w hw) (transition_nonneg g m w)
        _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_words_one g hstat, one_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro w _
          ring
    _ ≤ _ := add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hpoll (by positivity)).trans hbadPay)
  refine (centeredThird_le_rawThird g hstat _).trans ?_
  calc
    _ ≤ 8 * ((D * (B * L)) ^ 3 + 88 * D ^ 3) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 8 * ((D * (B * L)) ^ 3 + (88 * D ^ 3) * L ^ 3) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))) (by norm_num)
    _ = _ := by ring

private theorem scaledSplit_third (g : Gates F d) (m : ℕ) (r : Fin 2 → ℝ) (M : ℝ) :
    transitionMean g m (fun w => |projectedInnovation g (fun i => M * r i) m w| ^ 3) ≤
      4 * (transitionMean g m (fun w => |projectedInnovation g (debitRow (M * r 0)) m w| ^ 3) +
        transitionMean g m (fun w => |projectedInnovation g (entropyRow (M * r 1)) m w| ^ 3)) := by
  let X := projectedInnovation g (debitRow (M * r 0)) m
  let Y := projectedInnovation g (entropyRow (M * r 1)) m
  have he (w : IdleLaw.Word) : projectedInnovation g (fun i => M * r i) m w = X w + Y w := by
    simp only [X, Y, projectedInnovation_eq, debitRow, entropyRow, Fin.isValue, ite_true, one_ne_zero,
      ite_false, zero_mul, zero_add, add_zero]
  calc
    _ ≤ transitionMean g m (fun w => 4 * (|X w| ^ 3 + |Y w| ^ 3)) := by
      unfold transitionMean
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (transition_nonneg g m w)
      simp only [he]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans (by
        nlinarith only [mul_nonneg (add_nonneg (abs_nonneg (X w)) (abs_nonneg (Y w)))
          (sq_nonneg (|X w| - |Y w|))])
    _ = _ := by
      rw [transitionMean_mul]
      simp only [transitionMean, smul_eq_mul, mul_add, Finset.sum_add_distrib, X, Y]

/-- Main-level third absolute moments at the actual asymmetric score
normalization. The physical debit already carries a factor `1/M` on
the clipped event. The surprisal coordinate uses its coefficient bound
after multiplication by `M`. -/
theorem anisotropicMainThird_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K D : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax) (ha : 0 < a) (haH : a ≤ H)
    (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M₀ T : ℝ, 0 ≤ T ∧ ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
      ρ ≤ d.rate → d.rate ≤ rmax → a ≤ d.low → d.high ≤ H → x ≤ d.x₀ →
      d.list ⊆ modes → (d.list.card : ℝ) ≤ K → ∀ (g : Gates F d) {m : ℕ}, main d m →
      ∀ row : Fin 2 → ℝ, |row 0| ≤ D → |s.2.1 * row 1| ≤ D →
        transitionMean g m (fun w => |projectedInnovation g row m w| ^ 3) ≤
          T * (length₂ s / s.2.1) ^ 3 := by
  obtain ⟨B, hB, Mc, hc⟩ := main_clippedDebit_uniform ρ a x H K hρ ha hx (ha.le.trans haH) hK
  obtain ⟨Ms, S, hS, hs⟩ := mainProjectedThird_uniform F modes ρ rmax a H x K D
    hρ hr ha haH hx hx2 hK hD
  let A := 8 * ((D * B) ^ 3 + 88 * D ^ 3)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨max (max Mc Ms) (Real.exp 2), 4 * (A + S), by positivity, ?_⟩
  intro s hM₀ d hrate₀ hrate₁ hlo hhi hdx hmodes hK' g m hm row hrow0 hrow1
  let M := s.2.1
  let L := length₂ s
  have he : Real.exp 2 ≤ M := (le_max_right _ _).trans hM₀
  have hM : 0 < M := (Real.exp_pos _).trans_le he
  have hlog := (Real.le_log_iff_exp_le hM).mpr he
  have hL : 0 ≤ L := sq_nonneg _
  have hspace : 0 ≤ spacing s := div_nonneg (by positivity) (mul_nonneg hM.le hL)
  have hclip := (hc ((le_max_left Mc Ms).trans ((le_max_left _ _).trans hM₀))
    d hrate₀ hlo hdx hhi hK' g m hm).1
  have hdebit := debitThird_le g hm hM hlog hspace hB.le hD hrow0 hclip
  have hsurp := hs ((le_max_right Mc Ms).trans ((le_max_left _ _).trans hM₀))
    d hrate₀ hrate₁ hlo hhi hdx hmodes hK' g hm (entropyRow (M * row 1)) (by
      intro i
      fin_cases i
      · exact le_trans (le_of_eq (abs_zero : |(0 : ℝ)| = 0)) hD
      · exact hrow1)
  have hthird := (scaledSplit_third g m row M).trans
    (mul_le_mul_of_nonneg_left (add_le_add hdebit hsurp) (by norm_num : (0 : ℝ) ≤ 4))
  rw [scale_third, abs_of_pos hM] at hthird
  apply (mul_le_mul_iff_of_pos_left (pow_pos hM 3)).mp
  refine hthird.trans_eq ?_
  change 4 * (A * L ^ 3 + S * L ^ 3) = M ^ 3 * (4 * (A + S) * (L / M) ^ 3)
  field_simp [hM.ne']

/-- Data of a compact physical flight fitted to the original Cut.
The reference is stated in physical mass units to match the terminal
capacity theorem at the same completed cut. -/
structure FlightFit (W : Cut F) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin derivativeCap : ℝ) : Prop where
  radius_eq : W.radius = W.setting.2.1
  length_eq : W.contactLength = length₂ W.setting
  rate_lower : ρ ≤ W.mesh.rate
  rate_upper : W.mesh.rate ≤ rmax
  low_lower : a ≤ W.mesh.low
  high_upper : W.mesh.high ≤ H
  main_lower : x ≤ W.mesh.x₀
  modes_subset : W.mesh.list ⊆ modes
  mode_count : (W.mesh.list.card : ℝ) ≤ K
  entry_upper : IdleLaw.mass W.setting W.initial ≤ 2 * W.setting.2.1
  horizon : (W.steps : ℝ) * physicalStep W.setting ≤ Y
  derivative_bound : ∀ j < W.steps, ∀ i, |W.derivative j i| ≤ derivativeCap
  fitted : ∃ lo : ℝ, ∃ flight : RateBand (mainMassRate W.mesh F) lo
    (IdleLaw.mass W.setting W.initial / W.setting.2.1),
    flight.eulerConstant ≤ E ∧ W.mesh.x₀ + margin ≤ lo ∧
      (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration ∧
      ∀ j ≤ W.steps, W.radius * W.reference j 0 = W.setting.2.1 * physicalSample flight j

theorem sampledMass_eq (W : Cut F) {lo : ℝ}
    (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hR : W.radius = W.setting.2.1) {j : ℕ}
    (hfit : W.radius * W.reference j 0 = W.setting.2.1 * physicalSample flight j) :
    W.reference j 0 = physicalSample flight j :=
  mul_left_cancel₀ W.radius_pos.ne' (by simpa only [← hR] using hfit)

private theorem fittedRow_bounds (W : Cut F) {rmax Y Dcap : ℝ} (hDcap : 0 ≤ Dcap)
    (hrmax : 0 ≤ rmax) (hrate : W.mesh.rate ≤ rmax)
    (hcount : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y)
    (hD : ∀ j < W.steps, ∀ i, |W.derivative j i| ≤ Dcap)
    (href : W.reference W.steps 0 ∈ Icc (0 : ℝ) 2) {j : ℕ} (hj : j < W.steps) :
    let cap := Real.exp (Y * Dcap) * (4 * rmax + 1)
    |W.row j 0| ≤ cap ∧ |W.radius * W.row j 1| ≤ cap := by
  let A := W.contactLength / W.radius ^ 2
  let terminal := terminalScoreRow W.mesh (W.reference W.steps 0)
  let r := backwardRow A W.derivative terminal W.steps (j + 1)
  have hA : 0 ≤ A := div_nonneg W.contactLength_nonneg (sq_nonneg _)
  have hr : 0 ≤ W.mesh.rate := W.mesh.allowed.2.2.2.2.1.1.le
  have hterminal : rowNorm terminal ≤ 4 * rmax + 1 := by
    change |-2 * W.mesh.rate * W.reference W.steps 0| + |(1 : ℝ)| ≤ _
    have h := mul_le_mul hrate href.2 (show 0 ≤ W.reference W.steps 0 from href.1) hrmax
    rw [abs_one, neg_mul, neg_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr) href.1)]
    linarith only [h]
  have htime : ((W.steps - (j + 1) : ℕ) : ℝ) * (A * Dcap) ≤ Y * Dcap := by
    calc
      _ ≤ (W.steps : ℝ) * (A * Dcap) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (mul_nonneg hA hDcap)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcount hDcap
  have hnorm : rowNorm r ≤ Real.exp (Y * Dcap) * (4 * rmax + 1) :=
    (backwardRow_norm_le hA hDcap W.derivative terminal (Nat.succ_le_of_lt hj) hD).trans
      (mul_le_mul (Real.exp_le_exp.mpr htime) hterminal
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_nonneg _))
  have h1 : W.radius * W.row j 1 = r 1 := by
    change W.radius * (r 1 / W.radius) = r 1
    field_simp [W.radius_pos.ne']
  rw [h1]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg (r 1))).trans hnorm,
    (le_add_of_nonneg_left (abs_nonneg (r 0))).trans hnorm⟩

/-- The entire third absolute moment is bounded on the fitted original
Cut, uniformly in the compact design and the traversed subinterval. -/
theorem integratedThird_flight_uniform (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap) :
    ∃ M₀ C : ℝ, 0 ≤ C ∧ ∀ W : Cut F, M₀ ≤ W.setting.2.1 →
      FlightFit W modes ρ rmax a H x K Y E margin Dcap →
      integratedThird W.domain W.gates W.row W.steps W.initial ≤
        C * MainMassAsymptotic.noise W.setting.2.1 := by
  let D := Real.exp (Y * Dcap) * (4 * rmax + 1)
  have hrmax : 0 ≤ rmax := hρ.le.trans hr
  have hD : 0 ≤ D := by unfold D; positivity
  let P := momentConstant K D
  have hP : 0 ≤ P := by unfold P momentConstant; positivity
  obtain ⟨Mm, T, hT, hmain⟩ := anisotropicMainThird_uniform F modes ρ rmax a H x K D
    hρ hr ha haH hx hx2 hK hD
  obtain ⟨Me, he⟩ := eventually_deviationMass_le_rpow F modes ρ a x H K Y E margin 21
    hρ ha hx (ha.le.trans haH) hK hY hE hmargin
  have hloggrow := Real.tendsto_log_atTop.eventually
    ((Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop (1 : ℝ))
  obtain ⟨Mg, hg⟩ := eventually_atTop.1
    (hloggrow.and ((Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop (1 : ℝ))))
  refine ⟨max (max Mm Me) Mg, Y * T + Y * P, by positivity, ?_⟩
  intro W hM₀ fit
  obtain ⟨lo, flight, hEuler, hlo, hduration, hfit⟩ := fit.fitted
  let M := W.setting.2.1
  let L := length₂ W.setting
  have ⟨hlogsize, hlog, hM⟩ := hg M ((le_max_right _ _).trans hM₀)
  have hMpos : 0 < M := by linarith
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hLM : L ≤ M := by
    rw [Real.exp_log hMpos, le_div_iff₀ (sq_pos_of_pos (show 0 < Real.log M by linarith)), one_mul] at hlogsize
    exact hlogsize
  have hcount : (W.steps : ℝ) * W.contactLength ≤ Y * W.radius ^ 2 := by
    have h : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y := by
      simpa only [fit.radius_eq, fit.length_eq, physicalStep] using fit.horizon
    rwa [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos W.radius_pos)] at h
  have hcount₀ : (W.steps : ℝ) * (W.contactLength / W.radius ^ 2) ≤ Y := by
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos W.radius_pos)]
    exact hcount
  have hn : (W.steps : ℝ) ≤ Y * M ^ 2 := calc
    _ ≤ (W.steps : ℝ) * L := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
    _ ≤ _ := by simpa only [fit.length_eq, fit.radius_eq] using hcount
  have href (j : ℕ) (hj : j ≤ W.steps) : W.reference j 0 = physicalSample flight j :=
    sampledMass_eq W flight fit.radius_eq (hfit j hj)
  have hterminal : W.reference W.steps 0 ∈ Icc (0 : ℝ) 2 := by
    rw [href W.steps le_rfl]
    have ht := flight.position_mem ((W.steps : ℝ) * physicalStep W.setting)
    exact ⟨(show 0 ≤ lo by linarith only [hlo, fit.main_lower, hx, hmargin]).trans ht.1,
      ht.2.trans ((div_le_iff₀ hMpos).mpr fit.entry_upper)⟩
  have hrow (j : ℕ) (hj : j < W.steps) : |W.row j 0| ≤ D ∧ |M * W.row j 1| ≤ D := by
    simpa only [fit.radius_eq] using
      fittedRow_bounds W hDcap hrmax fit.rate_upper hcount₀ fit.derivative_bound hterminal hj
  have hmain' : mainThird W ≤ Y * T * L ^ 2 / M := by
    change mainThird W ≤ Y * T * length₂ W.setting ^ 2 / W.setting.2.1
    rw [← fit.radius_eq, ← fit.length_eq]
    apply mainThird_le W hT hcount
    intro j hj l _ _ hl
    rw [fit.radius_eq, fit.length_eq]
    exact hmain ((le_max_left Mm Me).trans ((le_max_left _ _).trans hM₀)) W.mesh
      fit.rate_lower fit.rate_upper fit.low_lower fit.high_upper fit.main_lower fit.modes_subset fit.mode_count
      W.gates hl (W.row j) (hrow j hj).1 (hrow j hj).2
  let bad := deviationEvent W.setting W.steps W.initial (fun j => W.reference j 0) margin
  have heventF := he ((le_max_right Mm Me).trans ((le_max_left _ _).trans hM₀))
    W.mesh fit.rate_lower fit.low_lower fit.main_lower fit.high_upper fit.mode_count fit.modes_subset W.gates
    W.steps W.initial fit.entry_upper flight hEuler hlo fit.horizon hduration
  have hevent : eventMass W.gates W.steps W.initial bad ≤ ENNReal.ofReal (M ^ (-(21 : ℝ))) := by
    refine (eventMass_le W.gates W.steps W.initial (a := bad) (fun w _ hw => ?_)).trans heventF
    obtain ⟨j, hj, hdev⟩ := hw
    exact ⟨j, hj, by simpa only [href j hj] using hdev⟩
  have hcover (j : ℕ) (hj : j < W.steps) (w : WordPath W.steps)
      (hw : 0 < pathWeight W.gates W.steps W.initial w)
      (hneg : ¬ main W.mesh (sourceLevel W.initial j w)) : bad w := by
    rw [sourceLevel, dite_eq_left hj] at hneg
    have hs := (levelAt_stationary W.domain W.gates W.initial_mem hj.le hw).2
    have hup := (mass_mono W.domain.spacing_pos.le hs).trans fit.entry_upper
    have hlow : IdleLaw.mass W.setting (levelAt W.initial hj.le w) / M < W.mesh.x₀ :=
      (div_lt_iff₀ hMpos).mpr (lt_of_not_ge (fun h => hneg ⟨h, hup⟩))
    have hmargin' : W.mesh.x₀ + margin ≤ W.reference j 0 := by
      rw [href j hj.le]
      exact hlo.trans (flight.position_mem ((j : ℝ) * physicalStep W.setting)).1
    refine ⟨j, hj.le, ?_⟩
    rw [abs_sub_comm]
    exact (show margin < W.reference j 0 - IdleLaw.mass W.setting (levelAt W.initial hj.le w) / M by
      linarith only [hlow, hmargin']).trans_le (le_abs_self _)
  have hlocal (j : ℕ) (hj : j < W.steps) (l : ℕ) (hl : l ≤ W.initial)
      (hstat : l ∈ stationaryUsed W.mesh) :
      transitionMean W.gates l (fun w => |projectedInnovation W.gates (W.row j) l w| ^ 3) ≤ P * M ^ 18 := by
    have hrow1 := (hrow j hj).2
    rw [abs_mul, abs_of_pos hMpos] at hrow1
    have hrow1' := (le_mul_of_one_le_left (abs_nonneg (W.row j 1)) hM).trans hrow1
    exact stationaryThird_le_massPower W.gates hstat fit.mode_count hD hM hL hLM
      ((mass_mono W.domain.spacing_pos.le hl).trans fit.entry_upper) (W.row j)
      (by intro i; fin_cases i; exact (hrow j hj).1; exact hrow1')
  have hMpow : 0 ≤ M ^ (-(21 : ℝ)) := Real.rpow_nonneg hMpos.le _
  have hoff := offMainThird_le_of_event W bad hMpow (mul_nonneg hP (pow_nonneg hMpos.le _))
    hevent hcover (fun j hj l hl hstat _ => hlocal j hj l hl hstat)
  have hoff' : offMainThird W ≤ Y * P / M := calc
    _ ≤ (W.steps : ℝ) * (P * M ^ 18 * M ^ (-(21 : ℝ))) := hoff
    _ ≤ (Y * M ^ 2) * (P * M ^ 18 * M ^ (-(21 : ℝ))) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = (Y * P) * (M ^ 20 * M ^ (-(21 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hMpos]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [integratedThird_eq_main_add_offMain]
  change mainThird W + offMainThird W ≤ (Y * T + Y * P) * (L ^ 2 / M)
  calc
    _ ≤ Y * T * L ^ 2 / M + Y * P / M := add_le_add hmain' hoff'
    _ ≤ Y * T * L ^ 2 / M + Y * P * L ^ 2 / M :=
      add_le_add le_rfl (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg hY.le hP) (one_le_pow₀ hL)) hMpos.le)
    _ = _ := by ring

/-- The exact convergence proposition of `AutonomousScoreLimit.Asymptotic.third`. -/
theorem asymptotic_third (F : Barrier) (modes : Finset ModeIndex)
    (ρ rmax a H x K Y E margin Dcap : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ rmax)
    (ha : 0 < a) (haH : a ≤ H) (hx : 0 < x) (hx2 : x ≤ 2) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) (hDcap : 0 ≤ Dcap)
    {ι : Type*} {f : Filter ι} (W : ι → Cut F)
    (hM : Tendsto (fun i => (W i).setting.2.1) f atTop)
    (hfit : ∀ᶠ i in f, FlightFit (W i) modes ρ rmax a H x K Y E margin Dcap) :
    Tendsto (fun i => integratedThird (W i).domain (W i).gates (W i).row (W i).steps (W i).initial)
      f (𝓝 0) := by
  obtain ⟨M₀, C, _, hbound⟩ := integratedThird_flight_uniform F modes
    ρ rmax a H x K Y E margin Dcap hρ hr ha haH hx hx2 hK hY hE hmargin hDcap
  have hlim := ((MainMassAsymptotic.noise_tendsto_zero.comp hM).const_mul C)
  rw [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · exact Filter.Eventually.of_forall fun i => by
      unfold integratedThird expectation transitionMean
      simp only [smul_eq_mul]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (pathWeight_nonneg _ _ _ _) (Finset.sum_nonneg fun a _ =>
          mul_nonneg (transition_nonneg _ _ _) (pow_nonneg (abs_nonneg _) _))
  · filter_upwards [hM.eventually_ge_atTop M₀, hfit] with i hi hW
    exact hbound (W i) hi hW

/-- Express the same centered score in a later fluctuation unit,
transporting its deterministic center in that unit as well. -/
theorem centeredScore_rescale (W : Cut F) {R' : ℝ} (hR' : 0 < R') (w : WordPath W.steps) :
    TerminalWalkCalibration.centeredScore W.gates W.steps W.initial R'
      (W.radius / R' * W.center) w =
      W.radius / R' * TerminalWalkCalibration.centeredScore W.gates W.steps W.initial
        W.radius W.center w := by
  unfold TerminalWalkCalibration.centeredScore
  field_simp [hR'.ne', W.radius_pos.ne']

/-- Comparison of the quantitative charge with any later radius
bounded above by a fixed multiple of the physical setting mass. -/
theorem noise_le_comparableRadius {M R' c : ℝ} (hM : 0 < M) (hR' : 0 < R') (h : R' ≤ c * M) :
    MainMassAsymptotic.noise M ≤ c * MainMassAsymptotic.contactLength M ^ 2 / R' := by
  unfold MainMassAsymptotic.noise
  rw [div_le_div_iff₀ hM hR']
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

open QG.Scalar.Barriers

/-- The finite-design `g₀` in Volume V `sp:V:stat-rates`, on the same
fixed design and scaled frequencies as `mainMassRate`. -/
def mainEntropyRate (d : Mesh s) (F : Barrier) (x : ℝ) : ℝ :=
  (∑ i ∈ mainBins d,
    let k := scaledFrequency s i.2
    let n := Γ F i.1.type i.1.degree (x * k) / (Real.exp (2 * d.rate * (x * k)) - 1)
    (1 + n) * Real.log (1 + n) - n * Real.log n) / length₂ s

theorem mainEntropyRate_continuousOn (d : Mesh s) (F : Barrier)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) :
    ContinuousOn (mainEntropyRate d F) (Ioi (0 : ℝ)) := by
  unfold mainEntropyRate
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro i hi
  let k := scaledFrequency s i.2
  let N (x : ℝ) := Γ F i.1.type i.1.degree (x * k) / (Real.exp (2 * d.rate * (x * k)) - 1)
  have hk : 0 < k := d.allowed.2.1.trans_le ((mem_mainBins_iff d hM hL i).mp hi).2.1
  have hrate : 0 < d.rate := d.allowed.2.2.2.2.1.1
  have hden (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < Real.exp (2 * d.rate * (x * k)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) (mul_pos hx hk)))
  have hn (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 0 < N x :=
    div_pos (transmission_bounds F i.1.high (mul_pos hx hk)).1 (hden x hx)
  have hΓ : ContinuousOn (Γ F i.1.type i.1.degree) (Ioi (0 : ℝ)) :=
    (gamma_smooth F i.1.high 0).continuousOn
  have hN : ContinuousOn N (Ioi (0 : ℝ)) := by
    have harg : Continuous (fun x : ℝ => x * k) := continuous_id.mul_const _
    have hΓ' := hΓ.comp harg.continuousOn (fun x hx => show 0 < x * k from mul_pos hx hk)
    have hden' : Continuous (fun x : ℝ => Real.exp (2 * d.rate * (x * k)) - 1) := by fun_prop
    exact hΓ'.div hden'.continuousOn (fun x hx => (hden x hx).ne')
  have hn1 : ContinuousOn (fun x => 1 + N x) (Ioi (0 : ℝ)) := continuousOn_const.add hN
  exact (hn1.mul (hn1.log fun x hx => (by linarith only [hn x hx] : 0 < 1 + N x).ne')).sub
    (hN.mul (hN.log fun x hx => (hn x hx).ne'))

open MeasureTheory

/-- The accumulated deterministic entropy of the same physical mass
flight, at elapsed time from the join. -/
def flightEntropy {d : Mesh s} {lo start : ℝ} (flight : RateBand (mainMassRate d F) lo start)
    (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, mainEntropyRate d F (flight.position u)

@[simp] theorem flightEntropy_zero {d : Mesh s} {lo start : ℝ}
    (flight : RateBand (mainMassRate d F) lo start) : flightEntropy flight 0 = 0 := by
  simp [flightEntropy]

/-- This primitive supplies the deterministic entropy ODE of the
completed physical comparison, including its zero initial datum. -/
theorem flightEntropy_hasDerivAt {d : Mesh s} {lo start : ℝ}
    (flight : RateBand (mainMassRate d F) lo start)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hlo : 0 < lo) (t : ℝ) :
    HasDerivAt (flightEntropy flight) (mainEntropyRate d F (flight.position t)) t := by
  let g (u : ℝ) := mainEntropyRate d F (flight.position u)
  have hg : Continuous g := continuousOn_univ.mp <|
    (mainEntropyRate_continuousOn d F hM hL).comp flight.position_continuous.continuousOn
      (fun u _ => show 0 < flight.position u from hlo.trans_le (flight.position_mem u).1)
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

/-- Volume V `sp:V:resolved` and `sp:V:noise` choose
`R (A_R - λ_R m_R²)` as the center in normalized score units. -/
def paperCenter (W : Cut F) {lo : ℝ}
    (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1)) :
    ℝ :=
  W.radius * (flightEntropy flight ((W.steps : ℝ) * physicalStep W.setting) -
    W.mesh.rate * (physicalSample flight W.steps) ^ 2)

/-- The exact deterministic center agrees with the terminal expansion on the same fitted
references. This is an identity for the given Cut when its center is supplied by the
finite-design ODE. -/
theorem centerMismatch_eq_zero (W : Cut F) {lo : ℝ}
    (flight : RateBand (mainMassRate W.mesh F) lo (IdleLaw.mass W.setting W.initial / W.setting.2.1))
    (hR : W.radius = W.setting.2.1)
    (hMass : W.radius * W.reference W.steps 0 = W.setting.2.1 * physicalSample flight W.steps)
    (hEntropy : W.reference W.steps 1 =
      flightEntropy flight ((W.steps : ℝ) * physicalStep W.setting))
    (hCenter : W.center = paperCenter W flight) :
    (W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate *
      (W.reference W.steps 0) ^ 2) / W.radius - W.center = 0 := by
  rw [sampledMass_eq W flight hR hMass, hEntropy, hCenter, paperCenter]
  field_simp [W.radius_pos.ne']
  ring

end QG.Scalar.Microscopic.PhysicalThird
