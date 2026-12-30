import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCofinalVisitSelection

/-! The failed-prefix probability at the actual terminal score count. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening stepAt)
open QG.Scalar.Evaporation TerminalWalkScore AutonomousMomentTransport
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalTerminalPrefix

open MainMassReference MainMassFlight MainWordBlock MainPrefix MainGeometricSmallWindow
open PhysicalShiftedWindow PhysicalCutCenter PhysicalThird
open private pathWeight_ofReal_total from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private lastBlock_time_le_noise from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCutFit

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Test the incoming level of the last block on the unmodified terminal
path, reading off its chronological prefix via the original path join. -/
def prefixFailure (t n m : ℕ) (hn : n ≤ t) (good : ℕ → Prop) (w : WordPath t) : Prop :=
  let k := t - n
  let u := (pathJoinEquiv n k).symm (cast (congrArg WordPath (Nat.add_sub_of_le hn).symm) w)
  ¬ good (terminalLevel k m u.1)

private theorem prefixFailure_concat_mass (g : Gates F d) (k n m : ℕ) (good : ℕ → Prop) :
    eventMass g (n + k) m (fun w =>
      ¬ good (terminalLevel k m ((pathJoinEquiv n k).symm w).1)) =
      failedPrefixMass g k m good := by
  unfold eventMass failedPrefixMass
  rw [← (pathJoinEquiv n k).tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro u
  simp only [Equiv.symm_apply_apply]
  by_cases hu : good (terminalLevel k m u)
  · simp [hu]
  · simp only [hu, not_false_eq_true, ite_true, ite_false]
    have he (v : WordPath n) := (pathJoin_original g m u v).2.1
    simp_rw [he, ENNReal.ofReal_mul (pathWeight_nonneg g k m u)]
    rw [ENNReal.tsum_mul_left, pathWeight_ofReal_total, mul_one]

private theorem eventMass_cast (g : Gates F d) {t' t m : ℕ} (h : t' = t)
    (a : WordPath t' → Prop) :
    eventMass g t m (fun w => a (cast (congrArg WordPath h.symm) w)) = eventMass g t' m a := by
  subst t
  rfl

/-- Under the original terminal-length law the prefix failure has exactly
the full prefix marginal. The ordinary conditional suffix contributes mass one. -/
theorem eventMass_prefixFailure_eq (g : Gates F d) {t n : ℕ} (m : ℕ) (hn : n ≤ t)
    (good : ℕ → Prop) :
    eventMass g t m (prefixFailure t n m hn good) =
      failedPrefixMass g (t - n) m good :=
  (eventMass_cast g (Nat.add_sub_of_le hn) _).trans (prefixFailure_concat_mass g (t - n) n m good)

variable {c : Constants} {x : Realized c} {f : Factors x} {v : Field x} {J : ℝ}
  {B : QG.Canonical.BH.System v f J F}

private theorem lastBlock_le_stepAt (S : CompactDesign) (P : Opening B s) (R u y : ℝ)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) (hfit : CutFit S P R u y) :
    lastBlock s ≤ stepAt P R u y := by
  have hε : 0 < P.d.ε := P.d.allowed.2.2.2.2.2.1.1
  have hperiod : 0 < period P.d := by unfold period; positivity
  change lastBlock s ≤ ⌊max (R ^ 3 * y - u - opens s) 0 / period P.d⌋₊
  exact (Nat.le_floor_iff (div_nonneg (le_max_right _ _) hperiod.le)).mpr
    ((le_div_iff₀ hperiod).mpr hfit.ageLower)

/-- At the original fitted score date the actual prefix of the
floor-four-fifths last block has failure mass at most M^(-p).
The fixed cap C may be the very cap produced by the main score window bound. -/
theorem eventually_failedPrefix_at_stepAt (S : CompactDesign) (F : Barrier) (C p : ℝ)
    (hC : 0 ≤ C) :
    ∃ M₀ : ℝ, ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting}
      {B : QG.Canonical.BH.System v f J F} (P : Opening B s) (R u y : ℝ),
      M₀ ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 →
      CutFit S P R u y → StationaryDomain P.d →
      let t := stepAt P R u y
      let n := lastBlock s
      n ≤ t ∧ failedPrefixMass P.gates (t - n) P.initial
        (MainBlockStart P.d S.frequencyUpper C 2 n) ≤ ENNReal.ofReal (s.2.1 ^ (-p)) := by
  obtain ⟨Mf, E, Dcap, hE, _, hflight⟩ := exists_fittedVisit (v := v) (f := f) (J := J) S F
  have herror := half_pos S.margin_pos
  obtain ⟨Md, hdev⟩ := eventually_deviationMass_le_rpow F S.modes
    S.rateLower S.frequencyLower S.xLower S.frequencyUpper S.modeCount
    (S.maxTime + 1) E (S.margin / 2) p S.rateLower_pos S.frequencyLower_pos S.xLower_pos
    (S.frequencyLower_pos.le.trans S.frequency_order) S.modeCount_nonneg
    (by linarith [S.maxTime_pos]) hE herror
  have hnoise : Tendsto (fun M => (S.frequencyUpper * C) * MainMassAsymptotic.noise M)
      atTop (nhds 0) := by
    simpa only [mul_zero] using MainMassAsymptotic.noise_tendsto_zero.const_mul (S.frequencyUpper * C)
  obtain ⟨Mr, hreserve⟩ := eventually_atTop.mp
    ((hnoise.eventually_le_const herror).and
      ((eventually_ge_atTop (1 : ℝ)).and
        (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))))
  refine ⟨max Mf (max Md Mr), ?_⟩
  intro s B P R u y hM hentry hfit domain
  obtain ⟨hinit, hM₀, hL, hlo, initialFlight, hF, _⟩ :=
    hflight P R u y ((le_max_left _ _).trans hM) hentry hfit domain
  obtain ⟨lo, flight, he, hmargin, hduration, _⟩ := hF.fitted
  change P.d.x₀ + S.margin ≤ lo at hmargin
  let t := stepAt P R u y
  let n := lastBlock s
  let k := t - n
  obtain ⟨hsmall, hM₁, hlog⟩ := hreserve s.2.1
    ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hL₁ : 1 ≤ length₂ s := one_le_pow₀ hlog
  have hcap : (n : ℝ) * (S.frequencyUpper * C * physicalStep s) ≤ S.margin / 2 := calc
    _ = (S.frequencyUpper * C) * ((n : ℝ) * physicalStep s) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (lastBlock_time_le_noise s hM₁ hL₁)
      (mul_nonneg (S.frequencyLower_pos.le.trans S.frequency_order) hC)).trans hsmall
  have hmain : P.d.x₀ + S.margin / 2 + (n : ℝ) * (S.frequencyUpper * C * physicalStep s) ≤ lo := by
    linarith only [hcap, hmargin]
  have hprefixTime : (k : ℝ) * physicalStep s ≤ (t : ℝ) * physicalStep s :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (physicalStep_pos hM₀ hL).le
  have hspace : 0 ≤ spacing s := div_nonneg (by positivity) (mul_nonneg hM₀.le (sq_nonneg _))
  have hupper : IdleLaw.mass s P.initial / s.2.1 ≤ 2 := (div_le_iff₀ hM₀).mpr hentry
  refine ⟨lastBlock_le_stepAt S P R u y hM₀ hL hfit, ?_⟩
  refine (failedPrefixMass_le_of_flight P.gates (k := k) hM₀ hspace hentry hupper flight hmain).trans ?_
  exact hdev ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    P.d hfit.rateLower hfit.low hfit.x₀ hfit.high hfit.modeCount hfit.modes P.gates k P.initial
    hentry flight he (by linarith only [hmargin, S.margin_pos])
    (hprefixTime.trans hF.horizon) (hprefixTime.trans hduration)


/-- Use the identical clipping cap in the original score theorem and in the
terminal-length failure event, at the exact rounded count and manuscript width. -/
theorem eventually_scoreWindow_at_stepAt (S : CompactDesign) (F : Barrier) (p : ℝ) :
    ∃ M₀ C A B μlo μhi slope : ℝ, 0 < C ∧
      ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting} {B₀ : QG.Canonical.BH.System v f J F}
        (P : Opening B₀ s) (R u y : ℝ),
        M₀ ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 → CutFit S P R u y →
        StationaryDomain P.d → 2 * (2 * Real.pi / length₂ s) ≤ P.d.high - P.d.low →
        let M := s.2.1
        let t := stepAt P R u y
        let n := lastBlock s
        ∃ hn : n ≤ t,
          let width := 2 * M ^ (1 / 10 : ℝ) + 10
          let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / M ^ 2)
          let W := width + δ + P.d.rate * ((n : ℝ) * (S.frequencyUpper * C * length₂ s / M)) ^ 2 +
            Real.log 2
          eventMass P.gates t P.initial
            (prefixFailure t n P.initial hn (MainBlockStart P.d S.frequencyUpper C 2 n)) ≤
              ENNReal.ofReal (M ^ (-p)) ∧
          ∀ shift : ℝ, scoreWindowMass P.gates t P.initial shift width ≤
            (ENNReal.ofReal ((2 * W / slope + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) +
              ENNReal.ofReal (Real.exp δ - 1) +
              (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * length₂ s))) +
              ENNReal.ofReal (M ^ (-p)) := by
  obtain ⟨Mw, C, A, B, μlo, μhi, slope, hC, _, _, _, _, hwindow⟩ :=
    eventually_mainCutScoreWindow F S.modes S.xLower 2 S.frequencyLower S.frequencyUpper
      S.rateLower S.rateUpper S.modeCount S.xLower_pos S.xLower_le S.frequencyLower_pos
      S.frequency_order S.rateLower_pos S.rate_order S.modeCount_nonneg
  obtain ⟨Mp, hprefix⟩ :=
    eventually_failedPrefix_at_stepAt (v := v) (f := f) (J := J) S F C p hC.le
  refine ⟨max 1 (max Mw Mp), C, A, B, μlo, μhi, slope, hC, ?_⟩
  intro s B₀ P R u y hM hentry hfit domain hband M t n
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hn₀ : 0 < n := by
    apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    exact_mod_cast Real.one_le_rpow hM₁ (by norm_num : (0 : ℝ) ≤ 4 / 5)
  obtain ⟨hn, hfailed⟩ :=
    hprefix P R u y ((le_max_right _ _).trans ((le_max_right _ _).trans hM)) hentry hfit domain
  refine ⟨hn, (eventMass_prefixFailure_eq P.gates P.initial hn _).le.trans hfailed, ?_⟩
  intro shift
  have hw := hwindow ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
    P.d hfit.low hfit.high hfit.x₀ hfit.rateLower hfit.rateUpper hfit.modes hfit.modeCount
    hband P.gates (t - n) n P.initial hn₀ (2 * M ^ (1 / 10 : ℝ) + 10) shift (by positivity)
  rw [Nat.add_sub_of_le hn] at hw
  exact hw.trans (add_le_add le_rfl hfailed)

section Cofinal

open QG.ScalarModel.RecordTape QG.Witness QG.Scalar.Records
open QG.Canonical.BH (origin sourceEnd)
open QG.Canonical.BH.IdleLaw (Live Table)
open QG.Canonical.BH.Page (pageDate)
open PhysicalStationaryOpening

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

/-- The existing joint cofinal selector can also pay the failed-prefix
threshold of its selected stage. It retains the same Page fitting test,
local and joint contact conditions, original gates and registered score date. -/
theorem exists_roundedTail_cofinalTerminalPrefix (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (clip : ℕ → ℝ) (hclip : ∀ k, 0 ≤ clip k) (p : ℝ)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (ready : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∀ (a : Live B), ready.dyadFloor ≤ a.val.1 → ∀ (T : Table B) {R y : ℝ}, 0 < R →
        |y - pageDate B.pair F i| ≤ C.radius →
        let S := fixedStageCompactDesign (A.stage a.val.1) maxTime hmax₀
        VisitRetained T i R S C.radius C.b C.m C.cap a →
        let P := T.atKey a
        StationaryDomain P.d →
        let t := stepAt P R (origin B.Y i R) y
        let n := lastBlock a.val
        ∃ hn : n ≤ t, eventMass P.gates t P.initial (prefixFailure t n P.initial hn
          (MainBlockStart P.d S.frequencyUpper (clip (A.stage a.val.1)) 2 n)) ≤
            ENNReal.ofReal (a.val.2.1 ^ (-p)) := by
  choose M hm using fun k =>
    eventually_failedPrefix_at_stepAt (v := v) (f := f) (J := J)
      (fixedStageCompactDesign k maxTime hmax₀) F (clip k) p (hclip k)
  have hready (k : ℕ) : ∀ᶠ j : ℕ in atTop, M k ≤ 0.45 * r j := by
    have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [ht.eventually_ge_atTop (M k / 0.45)] with j hj
    exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj).trans_eq (mul_comm _ _)
  let jointReady (k j : ℕ) (E : RoundedDyad D accept k j) := joint k j E ∧ M k ≤ 0.45 * r j
  have hsupply (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointReady k j E := by
    filter_upwards [supply k, hready k] with j hj hp
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hp⟩
  obtain ⟨C, A, hA, ⟨ready⟩⟩ :=
    exists_roundedTail_cofinalVisitReady i hmax₀ hmax hmesh jointReady hsupply
  refine ⟨C, A, ready, fun j hj => (hA j hj).1, ?_⟩
  intro a ha T R y hR hy S hret P domain t n
  have hpaid : M (A.stage a.val.1) ≤ a.val.2.1 :=
    ((hA a.val.1 (ready.tail_floor.trans ha)).2).trans a.property.2.1.1
  have hfit := (ready.fittedVisit a ha T hR hy hret domain).1
  obtain ⟨hn, hfailed⟩ := hm (A.stage a.val.1) P R (origin B.Y i R) y
    hpaid hret.2.2.2.1 hfit domain
  exact ⟨hn, (eventMass_prefixFailure_eq P.gates P.initial hn _).le.trans hfailed⟩

end Cofinal

end QG.Scalar.Microscopic.PhysicalTerminalPrefix
