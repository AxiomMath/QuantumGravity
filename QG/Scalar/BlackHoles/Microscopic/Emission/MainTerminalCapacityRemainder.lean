import QG.Scalar.BlackHoles.Microscopic.Emission.MainPrefixFlight
import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreLimit

/-! The capacity expansion at the original-path window. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.TerminalWalkCalibration
open QG.Scalar.Evaporation.AutonomousMomentTransport QG.Scalar.Evaporation.AutonomousScoreLimit
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassFlight MainMassReference MainMassAsymptotic
open private paths mem_paths expectation_const from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private expectation_mono_paths expectation_add from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
open private terminalLevel_le from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordCutEstimate
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

private theorem logarithmic_power_div_tendsto (n : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun M : ℝ => Real.log M ^ n / M ^ q) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) q hq).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  change (Real.log M) ^ (n : ℝ) * Real.exp (-q * Real.log M) = _
  rw [Real.rpow_natCast, neg_mul, Real.exp_neg, Real.rpow_def_of_pos hM, div_eq_mul_inv,
    mul_comm q (Real.log M)]

private theorem capacity_budget (C extra : ℝ) :
    ∀ᶠ M : ℝ in atTop,
      4 * Real.pi * (C * contactLength M ^ 2)^2 + (Real.log 2 + extra) ≤ M ^ (1 / 10 : ℝ) := by
  have hq : (0 : ℝ) < 1 / 10 := by norm_num
  have h₁ := (tendsto_const_nhds (x := 4 * Real.pi * C^2)).mul
    (logarithmic_power_div_tendsto 8 hq)
  have h₂ := (tendsto_const_nhds (x := Real.log 2 + extra)).mul
    (logarithmic_power_div_tendsto 0 hq)
  have hlim : Tendsto (fun M : ℝ =>
      (4 * Real.pi * C^2) * (Real.log M ^ (8 : ℕ) / M ^ (1/10 : ℝ)) +
      (Real.log 2 + extra) * (Real.log M ^ (0 : ℕ) / M ^ (1/10 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h₁.add h₂
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with M hM hsmall
  rw [← one_mul (M ^ (1 / 10 : ℝ)), ← div_le_iff₀ (Real.rpow_pos_of_pos hM _)]
  refine le_of_lt ?_
  convert hsmall using 1
  simp only [pow_zero, contactLength]
  ring

private theorem massFluctuation_eq_normalized {s : IdleLaw.Setting} {n m : ℕ}
    {R x z : ℝ} (hM : 0 < s.2.1) (href : R * x = s.2.1 * z) (w : WordPath n) :
    massFluctuation (s := s) n m R x w =
      s.2.1 * (IdleLaw.mass s (terminalLevel n m w) / s.2.1 - z) := by
  unfold massFluctuation IdleLaw.mass
  rw [href, mul_sub, mul_div_cancel₀ _ hM.ne']

/-- Except on an original-path event of any prescribed inverse-power mass, the nonlinear
terminal capacity and rounding contribute at most `M^(1/10)/R` to the score. The actual
path surprisal is retained in both sides. The normalization `R` may differ from the opening
mass `M`, with the reference rescaled accordingly. -/
theorem eventually_capacityRemainder_le (F : Barrier) (modes : Finset ModeIndex)
    (ρ a xlo H K Y E margin p : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) :
    ∃ M₀ : ℝ, ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → xlo ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        d.list ⊆ modes → ∀ (g : Gates F d) (n m : ℕ),
        IdleLaw.mass s m ≤ 2 * s.2.1 →
        ∀ {lo : ℝ} (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1)),
          flight.eulerConstant ≤ E → d.x₀ + margin ≤ lo →
          (n : ℝ) * physicalStep s ≤ Y → (n : ℝ) * physicalStep s ≤ flight.duration →
          ∀ {R : ℝ}, 0 < R → ∀ reference center : ℝ,
            let M := s.2.1
            let x := M * physicalSample flight n / R
            eventMass g n m (fun w =>
              M ^ (1 / 10 : ℝ) / R + |(reference - R ^ 2 * d.rate * x ^ 2) / R - center| <
                |centeredScore g n m R center w - projectedScore g n m R x reference w|) ≤
              ENNReal.ofReal (M ^ (-p)) := by
  obtain ⟨M₀,C,_,hfine⟩ :=
    eventually_fineDeviationMass_le_rpow F modes ρ a xlo H K Y E margin p hρ ha hxlo hH hK hY hE hmargin
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.1 ((capacity_budget C 0).and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨max M₀ M₁,?_⟩
  intro s hM d hr hl hx hh hc hmode g n m hent lo flight hf hlo htime htime' R hR reference center
  let M := s.2.1
  let x := M * physicalSample flight n / R
  have ⟨hbudget,hMpos⟩ := hM₁ M ((le_max_right _ _).trans hM)
  have hfine' := hfine ((le_max_left _ _).trans hM) d hr hl hx hh hc hmode g n m hent
    flight hf hlo htime htime'
  refine (eventMass_le g n m (fun w _ hw => ?_)).trans hfine'
  by_contra hn
  have hdev : |IdleLaw.mass s (terminalLevel n m w) / M - physicalSample flight n| ≤ C * noise M :=
    le_of_not_gt (fun h => hn ⟨n,le_rfl,h⟩)
  have hfluc := massFluctuation_eq_normalized (n := n) (m := m) hMpos
    (show R * x = M * physicalSample flight n by dsimp [x]; field_simp) w
  have hmass : |massFluctuation (s := s) n m R x w| ≤ C * contactLength M ^ 2 := by
    rw [hfluc,abs_mul,abs_of_pos hMpos]
    have he := mul_le_mul_of_nonneg_left hdev hMpos.le
    unfold MainMassAsymptotic.noise at he
    rw [show M * (C * (contactLength M ^ 2 / M)) = C * contactLength M ^ 2 by
      field_simp [hMpos.ne']] at he
    exact he
  have hrate : d.rate ≤ 4 * Real.pi := d.allowed.2.2.2.2.1.2.le
  have hc' := centeredScore_error g n m hR x reference center w hmass
  have hc'' := hc'.trans (add_le_add_left (div_le_div_of_nonneg_right
    ((add_le_add_left (mul_le_mul_of_nonneg_right hrate (sq_nonneg (C * contactLength M ^ 2))) _).trans
      (by simpa only [add_zero] using hbudget)) hR.le) _)
  exact (not_lt_of_ge hc'') hw

private theorem event_expectation_le {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}
    (D : StationaryDomain d) (g : Gates F d) (n m : ℕ) (hm : m ∈ stationaryUsed d)
    (event : WordPath n → Prop) {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B)
    (he : eventMass g n m event ≤ ENNReal.ofReal η) :
    expectation D g n m (fun w => if event w then B else 0) ≤ B * η := by
  have hsum : ENNReal.ofReal (∑ w ∈ paths D g n m,
      if event w then pathWeight g n m w else 0) = eventMass g n m event := by
    rw [eventMass, ENNReal.ofReal_sum_of_nonneg (fun w _ => by
      split_ifs <;> first | exact pathWeight_nonneg g n m w | rfl),
      tsum_eq_sum (s := paths D g n m)]
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    · intro w hw
      have hz := le_antisymm (le_of_not_gt (fun hp => hw ((mem_paths D g hm w).mpr hp)))
        (pathWeight_nonneg g n m w)
      simp [hz]
  have hreal := (ENNReal.ofReal_le_ofReal_iff hη).mp (hsum.le.trans he)
  calc
    _ = B * ∑ w ∈ paths D g n m, if event w then pathWeight g n m w else 0 := by
      rw [expectation, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [smul_eq_mul, mul_comm]
    _ ≤ B * η := mul_le_mul_of_nonneg_left hreal hB

private theorem terminalFluctuation_sq_le (W : Cut F) {z u η : ℝ}
    (hM : 0 < W.setting.2.1) (hη : 0 ≤ η)
    (hentry : IdleLaw.mass W.setting W.initial ≤ 2 * W.setting.2.1)
    (hz : z ∈ Icc (0 : ℝ) 2) (href : W.radius * W.reference W.steps 0 = W.setting.2.1 * z)
    (hdev : eventMass W.gates W.steps W.initial (fun w =>
      u < |IdleLaw.mass W.setting (terminalLevel W.steps W.initial w) / W.setting.2.1 - z|) ≤
        ENNReal.ofReal η) :
    expectation W.domain W.gates W.steps W.initial (fun w =>
      massFluctuation (s := W.setting) W.steps W.initial W.radius (W.reference W.steps 0) w ^ 2) ≤
        (W.setting.2.1 * u) ^ 2 + (2 * W.setting.2.1) ^ 2 * η := by
  let M := W.setting.2.1
  let f := massFluctuation (s := W.setting) W.steps W.initial W.radius (W.reference W.steps 0)
  let bad (w : WordPath W.steps) :=
    u < |IdleLaw.mass W.setting (terminalLevel W.steps W.initial w) / M - z|
  have hsample : M * z ∈ Icc (0 : ℝ) (2 * M) :=
    ⟨mul_nonneg hM.le hz.1, (mul_le_mul_of_nonneg_left hz.2 hM.le).trans_eq (mul_comm M 2)⟩
  have hwhole (w : WordPath W.steps) : |f w| ≤ 2 * M := by
    have hm : IdleLaw.mass W.setting (terminalLevel W.steps W.initial w) ∈ Icc 0 (2 * M) :=
      ⟨mul_nonneg (Nat.cast_nonneg _) W.domain.spacing_pos.le,
        (mass_mono W.domain.spacing_pos.le (terminalLevel_le w)).trans hentry⟩
    change |IdleLaw.mass W.setting (terminalLevel W.steps W.initial w) -
      W.radius * W.reference W.steps 0| ≤ _
    rw [href, abs_le]
    exact ⟨by linarith [hm.1, hsample.2], by linarith [hm.2, hsample.1]⟩
  have hmain (w : WordPath W.steps) (hw : ¬ bad w) : |f w| ≤ M * u := by
    dsimp only [f]
    rw [massFluctuation_eq_normalized hM href, abs_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hw) hM.le
  calc
    _ ≤ expectation W.domain W.gates W.steps W.initial
        (fun w => (M * u) ^ 2 + if bad w then (2 * M) ^ 2 else 0) := by
      apply expectation_mono_paths W.domain W.gates W.initial_mem
      intro w _
      change f w ^ 2 ≤ _
      rw [← sq_abs (f w)]
      by_cases hw : bad w
      · rw [ite_eq_left hw]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hwhole w) _).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · rw [ite_eq_right hw, add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmain w hw) _
    _ ≤ _ := by
      rw [expectation_add, expectation_const W.domain W.gates _ _ W.initial_mem]
      exact add_le_add le_rfl (event_expectation_le W.domain W.gates _ _ W.initial_mem
        bad hη (sq_nonneg _) hdev)

/-- All paths of the original finite law contribute to the exact terminal error. The
stopped estimate controls the curvature term with a rapid exception, and the entry mass
bounds that exception's cost. The cut's existing center and normalization are used
unchanged. -/
theorem eventually_terminalError_le (F : Barrier) (modes : Finset ModeIndex)
    (ρ a xlo H K Y E margin : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hxlo : 0 < xlo)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 < Y) (hE : 0 ≤ E) (hmargin : 0 < margin) :
    ∃ M₀ : ℝ, ∀ (W : Cut F), M₀ ≤ W.setting.2.1 →
      ρ ≤ W.mesh.rate → a ≤ W.mesh.low → xlo ≤ W.mesh.x₀ → W.mesh.high ≤ H →
      (W.mesh.list.card : ℝ) ≤ K → W.mesh.list ⊆ modes →
      IdleLaw.mass W.setting W.initial ≤ 2 * W.setting.2.1 →
      ∀ {lo : ℝ} (flight : RateBand (mainMassRate W.mesh F) lo
          (IdleLaw.mass W.setting W.initial / W.setting.2.1)),
        flight.eulerConstant ≤ E → W.mesh.x₀ + margin ≤ lo →
        (W.steps : ℝ) * physicalStep W.setting ≤ Y →
        (W.steps : ℝ) * physicalStep W.setting ≤ flight.duration →
        W.radius * W.reference W.steps 0 = W.setting.2.1 * physicalSample flight W.steps →
        W.terminalError ≤ W.setting.2.1 ^ (1 / 10 : ℝ) / W.radius +
          |(W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate *
            (W.reference W.steps 0) ^ 2) / W.radius - W.center| := by
  obtain ⟨M₀,C,_,hfine⟩ := eventually_fineDeviationMass_le_rpow
    F modes ρ a xlo H K Y E margin 2 hρ ha hxlo hH hK hY hE hmargin
  obtain ⟨M₁,hM₁⟩ := eventually_atTop.1
    ((capacity_budget C (16 * Real.pi)).and (eventually_gt_atTop (0 : ℝ)))
  refine ⟨max M₀ M₁,?_⟩
  intro W hM hr hl hx hh hc hmodes hent lo flight he hlo ht ht' href
  let M := W.setting.2.1
  let z := physicalSample flight W.steps
  have ⟨hbudget,hMpos⟩ := hM₁ M ((le_max_right _ _).trans hM)
  have hf := hfine ((le_max_left _ _).trans hM) W.mesh hr hl hx hh hc hmodes W.gates W.steps
    W.initial hent flight he hlo ht ht'
  have hdev := (terminalDeviation_le W.gates W.steps W.initial (physicalSample flight)
    (C * MainMassAsymptotic.noise M)).trans hf
  have hzmem : z ∈ Icc lo (IdleLaw.mass W.setting W.initial / M) := flight.position_mem _
  have hz : z ∈ Icc (0 : ℝ) 2 :=
    ⟨(by linarith [hzmem.1] : 0 ≤ z), hzmem.2.trans ((div_le_iff₀ hMpos).mpr hent)⟩
  have hsq := terminalFluctuation_sq_le W hMpos (Real.rpow_nonneg hMpos.le _) hent hz href hdev
  have hsimplify : (M * (C * MainMassAsymptotic.noise M)) ^ 2 + (2 * M) ^ 2 * M ^ (-(2 : ℝ)) =
      (C * contactLength M ^ 2) ^ 2 + 4 := by
    rw [Real.rpow_neg hMpos.le, Real.rpow_two]
    unfold MainMassAsymptotic.noise
    field_simp [hMpos.ne']; ring
  rw [hsimplify] at hsq
  have hrate : W.mesh.rate ≤ 4 * Real.pi := W.mesh.allowed.2.2.2.2.1.2.le
  have hratenonneg : 0 ≤ W.mesh.rate := W.mesh.allowed.2.2.2.2.1.1.le
  have hterm : W.mesh.rate * expectation W.domain W.gates W.steps W.initial (fun w =>
      massFluctuation (s := W.setting) W.steps W.initial W.radius (W.reference W.steps 0) w ^ 2) +
        Real.log 2 ≤ M ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ W.mesh.rate * ((C * contactLength M ^ 2) ^ 2 + 4) + Real.log 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hsq hratenonneg) _
      _ ≤ (4 * Real.pi) * ((C * contactLength M ^ 2) ^ 2 + 4) + Real.log 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_right hrate (by positivity)) _
      _ = 4 * Real.pi * (C * contactLength M ^ 2) ^ 2 + (Real.log 2 + 16 * Real.pi) := by ring
      _ ≤ _ := hbudget
  unfold Cut.terminalError
  have hdiv := div_le_div_of_nonneg_right hterm W.radius_pos.le
  rw [add_div, mul_div_right_comm] at hdiv
  linarith only [hdiv]

/-- The original center mismatch must tend to zero whenever the
terminal error tends to zero. The stopped mass estimate alone cannot
supply a bound on the selected deterministic center. -/
theorem centerMismatch_le_terminalError (W : Cut F) :
    |(W.radius ^ 2 * W.reference W.steps 1 - W.radius ^ 2 * W.mesh.rate *
      (W.reference W.steps 0) ^ 2) / W.radius - W.center| ≤ W.terminalError := by
  have hr : 0 ≤ W.mesh.rate := W.mesh.allowed.2.2.2.2.1.1.le
  have hsq : 0 ≤ expectation W.domain W.gates W.steps W.initial (fun w =>
      massFluctuation (s := W.setting) W.steps W.initial W.radius (W.reference W.steps 0) w ^ 2) := by
    rw [← expectation_const W.domain W.gates _ _ W.initial_mem (0 : ℝ)]
    exact expectation_mono_paths W.domain W.gates W.initial_mem (fun w _ => sq_nonneg _)
  unfold Cut.terminalError
  exact (le_add_of_nonneg_left (div_nonneg (Real.log_nonneg (by norm_num)) W.radius_pos.le)).trans
    (le_add_of_nonneg_left (mul_nonneg (div_nonneg hr W.radius_pos.le) hsq))

/-- The original additive score shift is carried intact by the
projected comparison, in the same units as the old-column score. -/
theorem shiftedScore_transport_le (W : Cut F) (shift : ℝ) :
    expectation W.domain W.gates W.steps W.initial (fun w =>
      |(pathSurprisal W.gates W.steps W.initial w -
          Real.log (dimension W.mesh (terminalLevel W.steps W.initial w)) + shift) / W.radius -
        (projectedSum W.gates W.row W.steps W.initial w + W.center + shift / W.radius)|) ≤
          W.projectedError + W.terminalError := by
  have hdiff (w : WordPath W.steps) :
      (pathSurprisal W.gates W.steps W.initial w -
          Real.log (dimension W.mesh (terminalLevel W.steps W.initial w)) + shift) / W.radius -
        (projectedSum W.gates W.row W.steps W.initial w + W.center + shift / W.radius) =
      centeredScore W.gates W.steps W.initial W.radius W.center w -
        projectedSum W.gates W.row W.steps W.initial w := by
    rw [add_div, centeredScore]
    ring
  simp_rw [hdiff]
  exact W.centeredError_le

end QG.Scalar.Microscopic.MainPrefix
