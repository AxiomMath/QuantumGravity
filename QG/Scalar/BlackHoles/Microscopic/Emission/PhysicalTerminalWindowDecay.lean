import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalTerminalPrefix

/-! Decay of the original shifted terminal-score window on the selected dyads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening stepAt Live Table)
open QG.Scalar.Evaporation TerminalWalkScore AutonomousMomentTransport
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalTerminalPrefix

open MainMassReference MainMassFlight MainPrefix MainWordBlock MainGeometricSmallWindow
open PhysicalShiftedWindow PhysicalCutCenter

/-- Use the existing last-block scale estimate for a bound whose
existential comparison constants have not been given sign assumptions. -/
private theorem eventually_terminalWindowBound_le (A B H C rateMax slope atom : ℝ)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hRate : 0 ≤ rateMax) (hAtom : 0 ≤ atom) :
    ∃ K > (0 : ℝ), ∀ᶠ M : ℝ in atTop, ∀ rate : ℝ, 0 ≤ rate → rate ≤ rateMax →
      let n := ⌊M ^ (4 / 5 : ℝ)⌋₊
      let L := (Real.log M) ^ 2
      let δ := (n : ℝ) * (2 * A + B * n) * (L ^ 2 / M ^ 2)
      let W := 2 * M ^ (1 / 10 : ℝ) + 10 + δ +
        rate * ((n : ℝ) * (H * C * L / M)) ^ 2 + Real.log 2
      (ENNReal.ofReal ((2 * W / slope + 1) * (atom / Real.sqrt (n : ℝ))) +
        ENNReal.ofReal (Real.exp δ - 1) + (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * L))) +
        ENNReal.ofReal (M ^ (-1 : ℝ)) ≤ ENNReal.ofReal (K * M ^ (-3 / 10 : ℝ)) := by
  let s := (|slope⁻¹| + 1)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨K, hK, hscale⟩ :=
    eventually_lastBlockScale |A| |B| H C rateMax s atom 1
      (abs_nonneg _) (abs_nonneg _) hH hC hRate hs hAtom zero_lt_one
  refine ⟨K, hK, ?_⟩
  filter_upwards [hscale, eventually_ge_atTop (1 : ℝ)] with M hscale hM rate hr hrate n L δ W
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  let δ₀ := (n : ℝ) * (2 * |A| + |B| * n) * (L ^ 2 / M ^ 2)
  let W₀ := 2 * M ^ (1 / 10 : ℝ) + 10 + δ₀ +
    rate * ((n : ℝ) * (H * C * L / M)) ^ 2 + Real.log 2
  have hδ : |δ| ≤ δ₀ := by
    have hAB : |2 * A + B * (n : ℝ)| ≤ 2 * |A| + |B| * n := by
      calc
        _ ≤ |2 * A| + |B * (n : ℝ)| := abs_add_le _ _
        _ = _ := by rw [abs_mul (2 : ℝ) A, abs_mul B (n : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg hn₀]
    dsimp only [δ, δ₀]
    rw [abs_mul, abs_mul, abs_of_nonneg hn₀,
      abs_of_nonneg (div_nonneg (sq_nonneg L) (sq_nonneg M))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (Nat.cast_nonneg n)) (by positivity)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hWidth : 0 ≤ 2 * M ^ (1 / 10 : ℝ) + 10 := by positivity
  have hCurv : 0 ≤ rate * ((n : ℝ) * (H * C * L / M)) ^ 2 := by positivity
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀, δ₀]; positivity
  have hW : |W| ≤ W₀ := by
    dsimp only [W, W₀]
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp hδ).1, hWidth, hCurv, hlog]
    · linarith only [(abs_le.mp hδ).2]
  have hinv : |slope⁻¹| ≤ s⁻¹ := by dsimp only [s]; rw [inv_inv]; linarith
  have hcoeff : 2 * W / slope + 1 ≤ 2 * W₀ / s + 1 := by
    simp only [div_eq_mul_inv, mul_assoc]
    have hprod : W * slope⁻¹ ≤ W₀ * s⁻¹ := calc
      _ ≤ |W * slope⁻¹| := le_abs_self _
      _ = |W| * |slope⁻¹| := abs_mul _ _
      _ ≤ W₀ * s⁻¹ := mul_le_mul hW hinv (abs_nonneg _) hW₀
    exact add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) le_rfl
  have hi : (2 * W / slope + 1) * (atom / Real.sqrt (n : ℝ)) ≤
      (2 * W₀ / s + 1) * (atom / Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hexp : Real.exp δ - 1 ≤ Real.exp δ₀ - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr ((le_abs_self δ).trans hδ)) _
  have hδ₀ : 0 ≤ δ₀ := by dsimp [δ₀]; positivity
  have hs₁ : 0 ≤ (2 * W₀ / s + 1) * (atom / Real.sqrt (n : ℝ)) := by positivity
  have hs₂ : 0 ≤ Real.exp δ₀ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ₀)
  have hs₃ : 0 ≤ (n : ℝ) * (11 * Real.exp (-4 * L)) := by positivity
  refine (add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hi)
    (ENNReal.ofReal_le_ofReal hexp)) le_rfl) le_rfl).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add hs₁ hs₂, ← ENNReal.ofReal_add (add_nonneg hs₁ hs₂) hs₃,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hs₁ hs₂) hs₃) (Real.rpow_nonneg hM₀ _)]
  exact ENNReal.ofReal_le_ofReal (hscale.2.2 rate hrate)

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

/-- The widened score tie has original path mass at most
`K * M^(-3/10)`, uniformly in the additive shift and retained date
at a fixed fitted design. -/
theorem eventually_scoreWindow_decay_at_stepAt (S : CompactDesign) (F : Barrier) :
    ∃ M₀ K : ℝ, 0 < K ∧
      ∀ {s : IdleLaw.Setting} {B₀ : QG.Canonical.BH.System v f J F}
        (P : Opening B₀ s) (R u y : ℝ),
        M₀ ≤ s.2.1 → IdleLaw.mass s P.initial ≤ 2 * s.2.1 → CutFit S P R u y →
        StationaryDomain P.d → ∀ shift : ℝ,
        scoreWindowMass P.gates (stepAt P R u y) P.initial shift (2 * s.2.1 ^ (1 / 10 : ℝ) + 10) ≤
          ENNReal.ofReal (K * s.2.1 ^ (-3 / 10 : ℝ)) := by
  obtain ⟨Mw, C, A, B, μlo, μhi, slope, hC, hwindow⟩ :=
    eventually_scoreWindow_at_stepAt (v := v) (f := f) (J := J) S F 1
  obtain ⟨K, hK, hscale⟩ := eventually_terminalWindowBound_le A B S.frequencyUpper C S.rateUpper
    slope (atomConstant μlo μhi) (S.frequencyLower_pos.le.trans S.frequency_order) hC.le
    (S.rateLower_pos.le.trans S.rate_order) (by unfold atomConstant; positivity)
  obtain ⟨Ms, hMs⟩ := eventually_atTop.mp (hscale.and
    (Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * (2 * Real.pi) / S.bandwidth))))
  refine ⟨max Mw Ms, K, hK, ?_⟩
  intro s B₀ P R u y hM hentry hfit domain shift
  obtain ⟨hscale, hlog⟩ := hMs s.2.1 ((le_max_right _ _).trans hM)
  have hlog₁ : 1 ≤ Real.log s.2.1 := (le_max_left _ _).trans hlog
  have hlogL : Real.log s.2.1 ≤ length₂ s := le_self_pow₀ hlog₁ (by decide)
  have hL : 0 < length₂ s := zero_lt_one.trans_le (hlog₁.trans hlogL)
  have hgrid : 2 * (2 * Real.pi / length₂ s) ≤ S.bandwidth := by
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact ((div_le_iff₀ S.bandwidth_pos).mp ((le_max_right _ _).trans hlog)).trans
      (mul_le_mul_of_nonneg_right hlogL S.bandwidth_pos.le) |>.trans_eq (mul_comm _ _)
  obtain ⟨_, _, hbound⟩ := hwindow P R u y ((le_max_left _ _).trans hM) hentry hfit domain
    (hgrid.trans hfit.bandwidth)
  exact (hbound shift).trans (hscale P.d.rate (S.rateLower_pos.le.trans hfit.rateLower) hfit.rateUpper)


section Cofinal

open QG.ScalarModel.RecordTape QG.Witness QG.Scalar.Records
open QG.Canonical.BH (origin sourceEnd)
open QG.Canonical.BH.Page (pageDate)
open PhysicalStationaryOpening
open private radius_window_bounds active_mass_bounds from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalShiftedWindow

variable {D : ℕ → StageDesign}
  {accept : ∀ (k : ℕ) (a : Live B) (L : LivePartnerLayout B.clock.s a.val),
    RoundedContact B a L k (D k) → Prop}

set_option maxHeartbeats 1000000 in
/-- Pay the score threshold and an arbitrarily prescribed positive
window tolerance before selecting the original cofinal stage. On each
retained key the bound is for the exact registered date and the
observation-radius width used by the old-score mixture. -/
theorem exists_roundedTail_cofinalTerminalWindow (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (tolerance : ℕ → ℝ) (hpos : ∀ k, 0 < tolerance k)
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (ready : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∀ (a : Live B), ready.dyadFloor ≤ a.val.1 → ∀ (T : Table B) {R y : ℝ}, 0 < R →
        R / 10 ≤ a.val.2.1 → |y - pageDate B.pair F i| ≤ C.radius →
        let S := fixedStageCompactDesign (A.stage a.val.1) maxTime hmax₀
        VisitRetained T i R S C.radius C.b C.m C.cap a →
        let P := T.atKey a
        StationaryDomain P.d → ∀ shift : ℝ,
        scoreWindowMass P.gates (stepAt P R (origin B.Y i R) y) P.initial shift
          (2 * R ^ (1 / 10 : ℝ) + 10) ≤ ENNReal.ofReal (tolerance (A.stage a.val.1)) := by
  choose M K hK hbound using fun k =>
    eventually_scoreWindow_decay_at_stepAt (v := v) (f := f) (J := J)
      (fixedStageCompactDesign k maxTime hmax₀) F
  have hsmall (k : ℕ) : ∀ᶠ m : ℝ in atTop, K k * m ^ (-3 / 10 : ℝ) ≤ tolerance k / 2 := by
    have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 10 by norm_num)).const_mul (K k)
    rw [mul_zero] at ht
    simpa only [neg_div] using ht.eventually (eventually_le_nhds (half_pos (hpos k)))
  choose Ms hMs using fun k => eventually_atTop.mp (hsmall k)
  let threshold (k : ℕ) := max (M k) (Ms k)
  have hready (k : ℕ) : ∀ᶠ j : ℕ in atTop, threshold k ≤ 0.45 * r j := by
    have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [ht.eventually_ge_atTop (threshold k / 0.45)] with j hj
    exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.45)).mp hj).trans_eq (mul_comm _ _)
  let jointReady (k j : ℕ) (E : RoundedDyad D accept k j) :=
    joint k j E ∧ threshold k ≤ 0.45 * r j
  have hsupply (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, jointReady k j E := by
    filter_upwards [supply k, hready k] with j hj hp
    obtain ⟨E, hE⟩ := hj
    exact ⟨E, hE, hp⟩
  obtain ⟨C, A, hA, ⟨ready⟩⟩ :=
    exists_roundedTail_cofinalVisitReady i hmax₀ hmax hmesh jointReady hsupply
  refine ⟨C, A, ready, fun j hj => (hA j hj).1, ?_⟩
  intro a ha T R y hR hRM hy S hret P domain shift
  let k := A.stage a.val.1
  have hpaid : threshold k ≤ a.val.2.1 :=
    ((hA a.val.1 (ready.tail_floor.trans ha)).2).trans a.property.2.1.1
  have hfit := (ready.fittedVisit a ha T hR hy hret domain).1
  have hpath (z : ℝ) := (hbound k P R (origin B.Y i R) y
    ((le_max_left _ _).trans hpaid) hret.2.2.2.1 hfit domain z).trans
      (ENNReal.ofReal_le_ofReal (hMs k _ ((le_max_right _ _).trans hpaid)))
  let W := 2 * a.val.2.1 ^ (1 / 10 : ℝ) + 10
  refine (scoreWindowMass_le_two _ _ _ shift _ W (radius_window_bounds hR hRM).1).trans
    ((add_le_add (hpath _) (hpath _)).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos (hpos k)).le (half_pos (hpos k)).le, add_halves]

open QG.Canonical.BH.IdleLaw (Chart Link Placement Sorted)
open QG.Scalar.Evaporation.TerminalWalkCalibration
open QG.Scalar.Evaporation.TerminalOldScore (bareEigenvalue)

set_option maxHeartbeats 1300000 in
/-- On the selected cofinal stages the literal old-score mixture has
a uniformly vanishing window factor on retained keys. The discarded
columns are charged at their original bare weight. -/
theorem exists_roundedTail_cofinalWalkScoreWindow (i : Bool) {maxTime : ℝ}
    (hmax₀ : 0 < maxTime) (hmax : pageDate B.pair F i - sourceEnd B.pair i < maxTime)
    (hmesh : mesh B.clock.s) (tolerance : ℕ → ℝ) (hpos : ∀ k, 0 < tolerance k)
    (htolerance : Tendsto tolerance atTop (𝓝 0))
    (joint : ∀ k j : ℕ, RoundedDyad D accept k j → Prop)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∃ E : RoundedDyad D accept k j, joint k j E) :
    ∃ (C : CofinalVisitParameters B i) (A : RoundedTail D accept)
      (_ : CofinalVisitReady C A maxTime hmax₀),
      (∀ j (hj : A.floor ≤ j), joint (A.stage j) j (A.dyad D accept j hj)) ∧
      ∀ ε > (0 : ℝ), ∃ R₀ > (0 : ℝ),
        ∀ {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
          {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
          {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L},
        R₀ ≤ R → ∀ (Z : Sorted N Occ i h) (y z : ℝ),
        |y - pageDate B.pair F i| ≤ C.radius →
        ∀ (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop),
        let fitted (a : Live B) := VisitRetained T i R (fixedStageCompactDesign (A.stage a.val.1)
          maxTime hmax₀) C.radius C.b C.m C.cap a
        (∀ a ∈ Z.settings, fitted a → StationaryDomain (T.atKey a).d) →
        let keep (a : Live B) (j : Fin (T.atKey a).orient) := retain a j ∧ fitted a
        let width := (2 * R ^ (1 / 10 : ℝ) + 10) / R
        (walkScoreMeasure Z y).real (Icc (z - width) (z + width)) ≤
          ε * oldColumnMass Z keep + oldColumnTail Z keep := by
  obtain ⟨C, A, ready, hA, hpath⟩ :=
    exists_roundedTail_cofinalTerminalWindow i hmax₀ hmax hmesh tolerance hpos joint supply
  refine ⟨C, A, ready, hA, fun ε hε => ?_⟩
  have hlim : Tendsto (fun j => tolerance (A.stage j)) atTop (𝓝 0) := htolerance.comp A.cofinal
  obtain ⟨floor, hfloor⟩ := eventually_atTop.mp
    ((hlim.eventually (eventually_le_nhds hε)).and (eventually_ge_atTop ready.dyadFloor))
  refine ⟨4 * r floor, by unfold r; positivity, ?_⟩
  intro R r₀ p Y T P Occ h L N hR Z y z hy retain fitted hdomain keep width
  have hR₀ : 0 < R := lt_of_lt_of_le (by unfold r; positivity) hR
  refine walkScoreMeasure_translated_window_le Z y hR₀ z _ ε keep ?_ hε.le
  intro a ha _ j hj
  have hdyad : floor ≤ a.val.1 := by
    by_contra! hn
    have hactive : R / 4 ≤ r a.val.1 := (Z.active a ha).2.1.1
    have hr : r a.val.1 < r floor := pow_lt_pow_right₀ (by norm_num) hn
    linarith only [hactive, hr, hR]
  obtain ⟨htol, hlate⟩ := hfloor a.val.1 hdyad
  exact (hpath a hlate T hR₀ (active_mass_bounds Z ha) hy hj.2 (hdomain a ha hj.2)
    (-Real.log (bareEigenvalue Z a j) - R * z)).trans (ENNReal.ofReal_le_ofReal htol)

open private walkScoreMeasure_isProbabilityMeasure from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

/-- Feed the path window into the strict score at the same date. The two clipped-mean
inequalities are the supplied reached-entropy comparison. Both the narrow tie and the atom
at zero use the window. -/
theorem originalScore_nearPeak_error_of_window
    {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
    {Y : Body.Assignment f p} {T : Table B} {P : Placement Y T}
    {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first} {L : Chart P} {N : Link P L}
    (Z : Sorted N Occ i h) (y : ℝ) (hR : 0 < R)
    (hmass : oldAverage Z (fun _ _ => 1) = 1) (hXi : Integrable id (walkScoreMeasure Z y))
    {a b u loss width tie : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (hwidth : (a + b) * u ≤ width)
    (hwindow : (walkScoreMeasure Z y).real (Icc (-width) width) ≤ tie)
    (hplus : -a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * u) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss)
    (hminus : a * u + clippedMean (walkScoreMeasure Z y) id ((a + b) * (-u)) -
      clippedMean (walkScoreMeasure Z y) id 0 ≤ loss) :
    |(TerminalOldScore.scores Z).prob y - b / (a + b)| ≤ loss / (u * (a + b)) + 2 * tie := by
  let μ := walkScoreMeasure Z y
  let : IsProbabilityMeasure μ := walkScoreMeasure_isProbabilityMeasure Z y hmass
  have hzero : 0 ≤ width := (mul_pos hab hu).le.trans hwidth
  have hsmall : μ.real {z : ℝ | |id z| ≤ (a + b) * u} ≤ tie :=
    (measureReal_mono fun z hz => by
      change |z| ≤ (a + b) * u at hz
      exact abs_le.mp (hz.trans hwidth)).trans hwindow
  have hatom : μ.real {z : ℝ | id z = 0} ≤ tie :=
    (measureReal_mono fun z hz => by
      change z = 0 at hz
      subst z
      exact ⟨neg_nonpos.mpr hzero, hzero⟩).trans hwindow
  have herr := strict_nearPeak_error μ id measurable_id hXi hu hab hsmall hatom hplus hminus
  change |μ.real (Ioi 0) - b / (a + b)| ≤ _ at herr
  rw [TerminalWalkScore.scores_prob_eq_walkProb, walkProb_eq_walkScoreMeasure Z y hR]
  linarith only [herr]

end Cofinal

end QG.Scalar.Microscopic.PhysicalTerminalPrefix
