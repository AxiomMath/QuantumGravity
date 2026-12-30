import QG.Scalar.BlackHoles.Microscopic.Emission.MainLastBlockScore
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! The shifted last-block window for the literal old-score mixture. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.TerminalWalkCalibration
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Microscopic.PhysicalShiftedWindow

open MainPrefix MainMassFlight MainWordBlock
open private scoreWindowMass_le_one from QG.Scalar.BlackHoles.Microscopic.Emission.MainWordCutScore

section Path

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Translation of a normalized window is an additive shift by `-R*z`
in the original path score. -/
theorem observableLaw_translated_window_eq (g : Gates F d) (n m : ℕ)
    {R : ℝ} (hR : 0 < R) (z shift width : ℝ) :
    (observableLaw g n m
      (fun w => centeredScore g n m R 0 w - (-shift) / R) : Measure ℝ).real
      (Icc (z - width / R) (z + width / R)) =
        (scoreWindowMass g n m (shift - R * z) width).toReal := by
  rw [← observableLaw_shift_window_eq g n m hR (shift - R * z) width,
    observableLaw_apply _ _ _ _ measurableSet_Icc,
    observableLaw_apply _ _ _ _ measurableSet_Icc]
  congr 1
  ext w
  simp only [mem_preimage, mem_Icc]
  have he : centeredScore g n m R 0 w - (-(shift - R * z)) / R =
      (centeredScore g n m R 0 w - (-shift) / R) - z := by
    field_simp [hR.ne']
    ring
  rw [he, neg_div R width]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

/-- An interval of half-width at most `2*B` is covered by the two
closed intervals of half-width `B` adjoining at its center. -/
theorem scoreWindowMass_le_two (g : Gates F d) (n m : ℕ) (shift width B : ℝ)
    (hwidth : width ≤ 2 * B) :
    scoreWindowMass g n m shift width ≤
      scoreWindowMass g n m (shift + B) B + scoreWindowMass g n m (shift - B) B := by
  unfold scoreWindowMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro w
  let q := shift + pathSurprisal g n m w - Real.log (dimension d (terminalLevel n m w))
  by_cases h : |q| ≤ width
  · have hl := (abs_le.mp h).1
    have hu := (abs_le.mp h).2
    rw [ite_eq_left h]
    by_cases hq : q ≤ 0
    · have hb : |shift + B + pathSurprisal g n m w -
          Real.log (dimension d (terminalLevel n m w))| ≤ B := by
        rw [abs_le]
        dsimp only [q] at hl hq
        constructor <;> linarith only [hl, hq, hwidth]
      rw [ite_eq_left hb]
      exact le_add_right le_rfl
    · have hb : |shift - B + pathSurprisal g n m w -
          Real.log (dimension d (terminalLevel n m w))| ≤ B := by
        rw [abs_le]
        dsimp only [q] at hu hq
        push Not at hq
        constructor <;> linarith only [hu, hq, hwidth]
      rw [ite_eq_left hb]
      exact le_add_left le_rfl
  · rw [ite_eq_right h]
    exact zero_le

end Path

section OldScore

open QG.Canonical.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalOldScore (bareEigenvalue)
open private oldColumnLaw oldAverage_mono walkScoreMeasure_apply
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

/-- The exact closed-window identity on the registered count and the
original bare column eigenvalues. -/
theorem walkScoreMeasure_translated_window_eq (y : ℝ) (hR : 0 < R) (z width : ℝ) :
    (walkScoreMeasure Z y).real (Icc (z - width / R) (z + width / R)) =
      oldAverage Z (fun a j =>
        let P := T.atKey a
        let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
        (scoreWindowMass P.gates n P.initial (-Real.log (bareEigenvalue Z a j) - R * z) width).toReal) := by
  rw [walkScoreMeasure_apply]
  congr 1
  funext a j
  unfold oldColumnLaw
  dsimp only
  simpa only [neg_neg] using observableLaw_translated_window_eq (T.atKey a).gates
    (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
    (T.atKey a).initial hR z (-Real.log (bareEigenvalue Z a j)) width

/-- Literal bare weight of a predicate on old columns. -/
def oldColumnMass (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop) : ℝ :=
  oldAverage Z (fun a j => if retain a j then 1 else 0)

/-- Literal bare weight left outside a predicate on old columns. -/
def oldColumnTail (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop) : ℝ :=
  oldAverage Z (fun a j => if retain a j then 0 else 1)

theorem oldColumnMass_le_total (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop) :
    oldColumnMass Z retain ≤ ∑ a ∈ Z.settings, Z.bareWeight a := by
  rw [← oldAverage_one Z]
  apply oldAverage_mono
  intro a _ _ j
  split_ifs <;> norm_num

/-- Charge rejected old columns once, and then charge retained columns
whose keys fail the cut fit. -/
theorem oldColumnTail_and (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop)
    (fit : Live B → Prop) :
    oldColumnTail Z (fun a j => retain a j ∧ fit a) =
      oldColumnTail Z retain + oldColumnMass Z (fun a j => retain a j ∧ ¬fit a) := by
  unfold oldColumnTail oldColumnMass oldAverage
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hw
  · rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hk : retain a j <;> by_cases hf : fit a <;> simp [hk, hf]
  · simp

/-- A path estimate on retained columns and the probability bound on all
other columns, with both contributions at their literal old weights. -/
theorem walkScoreMeasure_translated_window_le (y : ℝ) (hR : 0 < R) (z width C : ℝ)
    (retained : ∀ a : Live B, Fin (T.atKey a).orient → Prop)
    (hpath : ∀ a ∈ Z.settings, 0 < Z.bareWeight a → ∀ j, retained a j →
      let P := T.atKey a
      let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
      scoreWindowMass P.gates n P.initial (-Real.log (bareEigenvalue Z a j) - R * z) width ≤
        ENNReal.ofReal C)
    (hC : 0 ≤ C) :
    (walkScoreMeasure Z y).real (Icc (z - width / R) (z + width / R)) ≤
      C * oldColumnMass Z retained + oldColumnTail Z retained := by
  rw [walkScoreMeasure_translated_window_eq Z y hR z width]
  unfold oldColumnMass oldColumnTail
  calc
    _ ≤ oldAverage Z (fun a j => if retained a j then C else 1) := by
      apply oldAverage_mono
      intro a ha hw j
      dsimp only
      split_ifs with hr
      · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hpath a ha hw j hr)).trans_eq
          (ENNReal.toReal_ofReal hC)
      · exact (ENNReal.toReal_mono ENNReal.one_ne_top
          (scoreWindowMass_le_one _ _ _ _ _)).trans_eq ENNReal.toReal_one
    _ = _ := by
      unfold oldAverage
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs with hw
      · simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      · ring

end OldScore

open QG.Canonical.BH.IdleLaw
open MainMassReference
open Filter

/-- Fixed bounds for the compact stage of the installed design. -/
structure CompactDesign where
  modes : Finset ModeIndex
  xLower : ℝ
  frequencyLower : ℝ
  frequencyUpper : ℝ
  rateLower : ℝ
  rateUpper : ℝ
  modeCount : ℝ
  bandwidth : ℝ
  maxTime : ℝ
  margin : ℝ
  xLower_pos : 0 < xLower
  xLower_le : xLower ≤ 2
  frequencyLower_pos : 0 < frequencyLower
  frequency_order : frequencyLower ≤ frequencyUpper
  rateLower_pos : 0 < rateLower
  rate_order : rateLower ≤ rateUpper
  modeCount_nonneg : 0 ≤ modeCount
  bandwidth_pos : 0 < bandwidth
  maxTime_pos : 0 < maxTime
  margin_pos : 0 < margin

/-- The block length in contact counts, using the physical mass of this key. -/
def lastBlock (s : IdleLaw.Setting) : ℕ := ⌊s.2.1 ^ (4 / 5 : ℝ)⌋₊

section Count

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

/-- Exact inclusive lower and strict upper age limits for the clamped
registered count, with room for the last block and for the fitted prefix. -/
theorem stepAt_prefix_iff (P : Opening B s) (R u y limit : ℝ) (n : ℕ)
    (hperiod : 0 < period P.d) (hstep : 0 < physicalStep s) (hlimit : 0 ≤ limit) :
    let t := stepAt P R u y
    let age := max (R^3 * y - u - opens s) 0
    (n ≤ t ∧ ((t - n : ℕ) : ℝ) * physicalStep s ≤ limit) ↔
      (n : ℝ) * period P.d ≤ age ∧
        age < ((n + ⌊limit / physicalStep s⌋₊ + 1 : ℕ) : ℝ) * period P.d := by
  dsimp only
  let age := max (R^3 * y - u - opens s) 0
  let q := age / period P.d
  let b := limit / physicalStep s
  have hq : 0 ≤ q := div_nonneg (le_max_right _ _) hperiod.le
  have hb : 0 ≤ b := div_nonneg hlimit hstep.le
  change (n ≤ ⌊q⌋₊ ∧ ((⌊q⌋₊ - n : ℕ) : ℝ) * physicalStep s ≤ limit) ↔
    (n : ℝ) * period P.d ≤ age ∧
      age < ((n + ⌊b⌋₊ + 1 : ℕ) : ℝ) * period P.d
  rw [← le_div_iff₀ hperiod, ← div_lt_iff₀ hperiod, ← Nat.le_floor_iff hq,
    ← Nat.floor_lt hq, ← le_div_iff₀ hstep, ← Nat.le_floor_iff hb,
    Nat.sub_le_iff_le_add, Nat.add_comm ⌊b⌋₊ n, Nat.lt_succ_iff]

/-- The conditions on an installed opening at this exact score date.
The travel time ends at the buffered main-range level. -/
structure CutFit (S : CompactDesign) (P : Opening B s) (R u y : ℝ) : Prop where
  low : S.frequencyLower ≤ P.d.low
  high : P.d.high ≤ S.frequencyUpper
  x₀ : S.xLower ≤ P.d.x₀
  rateLower : S.rateLower ≤ P.d.rate
  rateUpper : P.d.rate ≤ S.rateUpper
  modes : P.d.list ⊆ S.modes
  modeCount : (P.d.list.card : ℝ) ≤ S.modeCount
  bandwidth : S.bandwidth ≤ P.d.high - P.d.low
  entryMargin : P.d.x₀ + 2 * S.margin ≤ IdleLaw.mass s P.initial / s.2.1
  ageLower : (lastBlock s : ℝ) * period P.d ≤ max (R^3 * y - u - opens s) 0
  ageUpper :
    let duration := travelTime (mainMassRate P.d F)
      (IdleLaw.mass s P.initial / s.2.1) (P.d.x₀ + 2 * S.margin)
    let prefixLimit := min S.maxTime duration
    max (R^3 * y - u - opens s) 0 <
      ((lastBlock s + ⌊prefixLimit / physicalStep s⌋₊ + 1 : ℕ) : ℝ) * period P.d

/-- Any lower date margin for the chosen observation must fit under the
same strict upper age limit. This applies to `q = P.noSlots` when the
score date is also required to follow the terminal observation. -/
theorem CutFit.date_margin_lt {S : CompactDesign} {P : Opening B s} {R u y : ℝ}
    (hfit : CutFit S P R u y) (q : ℕ) (extra : ℝ)
    (hdate : QG.Canonical.BH.IdleLaw.date P u q + extra ≤ R^3 * y) :
    let duration := travelTime (mainMassRate P.d F)
      (IdleLaw.mass s P.initial / s.2.1) (P.d.x₀ + 2 * S.margin)
    let prefixLimit := min S.maxTime duration
    (q : ℝ) * period P.d + extra <
      ((lastBlock s + ⌊prefixLimit / physicalStep s⌋₊ + 1 : ℕ) : ℝ) * period P.d := by
  unfold QG.Canonical.BH.IdleLaw.date at hdate
  have hage : (q : ℝ) * period P.d + extra ≤ R^3 * y - u - opens s := by linarith only [hdate]
  exact (hage.trans (le_max_left _ _)).trans_lt hfit.ageUpper

end Count

private theorem radius_window_bounds {M R : ℝ} (hR : 0 < R) (hM : R / 10 ≤ M) :
    2 * R ^ (1 / 10 : ℝ) + 10 ≤ 2 * (2 * M ^ (1 / 10 : ℝ) + 10) ∧
      M ^ (-3 / 10 : ℝ) ≤ 10 * R ^ (-3 / 10 : ℝ) := by
  have hM₀ : 0 < M := (by positivity : 0 < R / 10).trans_le hM
  have hscale : ((2 : ℝ)^10) ^ (1 / 10 : ℝ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hwidth : R ^ (1 / 10 : ℝ) ≤ 2 * M ^ (1 / 10 : ℝ) := by
    calc
      _ ≤ (((2 : ℝ)^10) * M) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow hR.le (by nlinarith only [hM, hM₀]) (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by positivity) hM₀.le, hscale]
  have hrate : ((10 : ℝ) ^ (-3 / 10 : ℝ))⁻¹ ≤ 10 := by
    rw [← Real.rpow_neg (by norm_num), show -(-3 / 10 : ℝ) = 3 / 10 by norm_num]
    calc
      _ ≤ (10 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  refine ⟨by linarith only [hwidth], ?_⟩
  calc
    _ ≤ (R / 10) ^ (-3 / 10 : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hM (by norm_num)
    _ = R ^ (-3 / 10 : ℝ) / (10 : ℝ) ^ (-3 / 10 : ℝ) := Real.div_rpow hR.le (by norm_num) _
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm 10]
      exact mul_le_mul_of_nonneg_left hrate (Real.rpow_nonneg hR.le _)

section FittedMixture

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}

private theorem active_mass_bounds {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
    {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
    {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
    (Z : Sorted N A i h) {a : Live B} (ha : a ∈ Z.settings) :
    R / 10 ≤ a.val.2.1 := by
  have hr := (Z.active a ha).2.1.1
  have hm := a.property.2.1.1
  change R / 4 ≤ r a.val.1 at hr
  change (0.45 : ℝ) * r a.val.1 ≤ a.val.2.1 at hm
  have hpos : 0 < r a.val.1 := by unfold r; positivity
  linarith only [hr, hm, hpos]

set_option maxHeartbeats 800000 in
private theorem eventually_fitted_path_window (S : CompactDesign) (F : Barrier) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}
        (P : Opening B s) (R u y : ℝ), R₀ ≤ R → R / 10 ≤ s.2.1 →
      IdleLaw.mass s P.initial ≤ 2 * s.2.1 → CutFit S P R u y →
      ∀ shift : ℝ,
      scoreWindowMass P.gates (stepAt P R u y) P.initial shift
        (2 * R ^ (1 / 10 : ℝ) + 10) ≤ ENNReal.ofReal (C * R ^ (-3 / 10 : ℝ)) := by
  obtain ⟨lower, upper, lip, hlower, _, hband⟩ :=
    uniformRateBand F S.modes S.rateLower S.frequencyLower S.frequencyUpper S.modeCount
      S.bandwidth S.xLower 2 S.rateLower_pos S.frequencyLower_pos
      (S.frequencyLower_pos.trans_le S.frequency_order) S.modeCount_nonneg
      S.bandwidth_pos S.xLower_pos S.xLower_le
  let E := (lip : ℝ) * upper^2 / lower
  have hE : 0 ≤ E := div_nonneg (mul_nonneg lip.coe_nonneg (sq_nonneg _)) hlower.le
  obtain ⟨M₀, C, hC, hbound⟩ :=
    eventually_mainLastBlockWindow F S.modes S.xLower 2 S.frequencyLower S.frequencyUpper
      S.rateLower S.rateUpper S.modeCount S.maxTime E S.margin S.xLower_pos S.xLower_le
      S.frequencyLower_pos S.frequency_order S.rateLower_pos S.rate_order S.modeCount_nonneg
      S.maxTime_pos hE S.margin_pos
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually_ge_atTop
    (max 1 (2 * (2 * Real.pi) / S.bandwidth)))
  let Mmin := max 1 (max M₀ M₁)
  refine ⟨10 * Mmin, 20 * C, ?_, by positivity, ?_⟩
  · have : 1 ≤ Mmin := le_max_left _ _
    linarith
  intro B s P R u y hR hRM hentry hfit shift
  have hR₀ : 0 < R := by
    have : 1 ≤ Mmin := le_max_left _ _
    linarith only [hR, this]
  let M := s.2.1
  let t := stepAt P R u y
  let n := lastBlock s
  have hMmin : Mmin ≤ M := by linarith only [hR, hRM]
  have hM : 0 < M := (by positivity : 0 < R / 10).trans_le hRM
  have hlog := hM₁ M ((le_max_right _ _).trans ((le_max_right _ _).trans hMmin))
  have hL₁ : 1 ≤ length₂ s := one_le_pow₀ ((le_max_left _ _).trans hlog)
  have hgrid : 2 * (2 * Real.pi / length₂ s) ≤ S.bandwidth := by
    have h := (div_le_iff₀ S.bandwidth_pos).mp ((le_max_right _ _).trans hlog)
    have hlog₁ := (le_max_left _ _).trans hlog
    have hlogL : Real.log M ≤ length₂ s := le_self_pow₀ hlog₁ (by decide)
    have hL : 0 < length₂ s := zero_lt_one.trans_le hL₁
    rw [← mul_div_assoc, div_le_iff₀ hL]
    exact h.trans (by
      rw [mul_comm S.bandwidth (length₂ s)]
      exact mul_le_mul_of_nonneg_right hlogL S.bandwidth_pos.le)
  have hstart : IdleLaw.mass s P.initial / M ≤ 2 := (div_le_iff₀ hM).2 hentry
  have hlo : S.xLower ≤ P.d.x₀ + 2 * S.margin := by
    have := hfit.x₀
    linarith only [this, S.margin_pos]
  obtain ⟨flight, hlow, hupp, hlip⟩ := hband P.d hM hL₁ hfit.rateLower hfit.low hfit.high
    hfit.modeCount hfit.modes hfit.bandwidth hgrid hlo hfit.entryMargin hstart
  have hflight : flight.eulerConstant ≤ E := by
    unfold RateBand.eulerConstant E
    rw [hlow, hupp, hlip]
  have hperiod : 0 < period P.d := by
    have heps : 0 < P.d.ε := P.d.allowed.2.2.2.2.2.1.1
    have hL : 0 < length₂ s := zero_lt_one.trans_le hL₁
    unfold period
    positivity
  have hstep := physicalStep_pos hM (zero_lt_one.trans_le hL₁)
  obtain ⟨hnt, htime⟩ := (stepAt_prefix_iff P R u y
    (min S.maxTime flight.duration) n hperiod hstep
    (le_min S.maxTime_pos.le flight.duration_nonneg)).2 ⟨hfit.ageLower, hfit.ageUpper⟩
  have htime' := le_min_iff.mp htime
  have hpath := hbound ((le_max_left _ _).trans ((le_max_right _ _).trans hMmin)) P.d
    hfit.low hfit.high hfit.x₀ hfit.rateLower hfit.rateUpper hfit.modes hfit.modeCount
    (hgrid.trans hfit.bandwidth) P.gates (t - n) P.initial hentry hstart flight hflight le_rfl
    htime'.1 htime'.2
  obtain ⟨hwidth, hrate⟩ := radius_window_bounds hR₀ hRM
  change ∀ shift : ℝ, scoreWindowMass P.gates (n + (t - n)) P.initial shift
    (2 * M ^ (1 / 10 : ℝ) + 10) ≤ ENNReal.ofReal (C * M ^ (-3 / 10 : ℝ)) at hpath
  rw [Nat.add_sub_of_le hnt] at hpath
  refine (scoreWindowMass_le_two _ _ _ _ _ _ hwidth).trans ?_
  refine (add_le_add (hpath _) (hpath _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * (10 * R ^ (-3 / 10 : ℝ)) + C * (10 * R ^ (-3 / 10 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hrate hC.le) (mul_le_mul_of_nonneg_left hrate hC.le)
    _ = _ := by ring

/-- The installed stationary input supplies the upper mass bound for
the same opening that supplies the original path law. -/
theorem stationary_entry_mass_le (W : PhysicalStationaryOpening.Family B) (a : Live B) :
    IdleLaw.mass a.val (W.table.atKey a).initial ≤ 2 * a.val.2.1 :=
  (W.atKey a).entryBand.2

set_option maxHeartbeats 400000 in
/-- The normalized closed-window bound at any registered date, uniform
in its center. Rejected columns and unfitted keys are paid at exact old
weight. Apply `stationary_entry_mass_le` for the installed stationary table. -/
theorem eventually_walkScoreMeasure_translated_window (S : CompactDesign) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
        {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
        {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L},
      R₀ ≤ R → ∀ (Z : Sorted N A i h) (y z : ℝ)
        (retain : ∀ a : Live B, Fin (T.atKey a).orient → Prop),
      (∀ a ∈ Z.settings, IdleLaw.mass a.val (T.atKey a).initial ≤ 2 * a.val.2.1) →
      let fitted := fun a : Live B => CutFit S (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y
      let width := (2 * R ^ (1 / 10 : ℝ) + 10) / R
      (walkScoreMeasure Z y).real (Icc (z - width) (z + width)) ≤
        C * R ^ (-3 / 10 : ℝ) *
          oldColumnMass Z (fun a j => retain a j ∧ fitted a) +
        oldColumnTail Z (fun a j => retain a j ∧ fitted a) := by
  obtain ⟨R₀, C, hR₀, hC, hpath⟩ := eventually_fitted_path_window (v := v) (f := f) (J := J) S F
  refine ⟨R₀, C, hR₀, hC, ?_⟩
  intro i R r₀ p Y T D A h L N hR Z y z retain hentry
  have hRpos := hR₀.trans_le hR
  let u := QG.Canonical.BH.origin B.Y i R
  let keep := fun (a : Live B) (j : Fin (T.atKey a).orient) => retain a j ∧ CutFit S (T.atKey a) R u y
  let width := 2 * R ^ (1 / 10 : ℝ) + 10
  let rate := C * R ^ (-3 / 10 : ℝ)
  have hr : 0 ≤ rate := by dsimp only [rate]; positivity
  refine walkScoreMeasure_translated_window_le Z y hRpos z width rate keep ?_ hr
  intro a ha _ j hj
  exact hpath (T.atKey a) R u y hR (active_mass_bounds Z ha) (hentry a ha) hj.2 _

/-- Specialize the window to the table built from the original stationary
openings, with its entry estimate discharged. -/
theorem eventually_stationary_walkScoreMeasure_translated_window (S : CompactDesign)
    (W : PhysicalStationaryOpening.Family B) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
      ∀ {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
        {Y : Body.Assignment f p} {D : Placement Y W.table}
        {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L},
      R₀ ≤ R → ∀ (Z : Sorted N A i h) (y z : ℝ)
        (retain : ∀ a : Live B, Fin (W.table.atKey a).orient → Prop),
      let fitted := fun a : Live B => CutFit S (W.table.atKey a) R (QG.Canonical.BH.origin B.Y i R) y
      let width := (2 * R ^ (1 / 10 : ℝ) + 10) / R
      (walkScoreMeasure Z y).real (Icc (z - width) (z + width)) ≤
        C * R ^ (-3 / 10 : ℝ) *
          oldColumnMass Z (fun a j => retain a j ∧ fitted a) +
        oldColumnTail Z (fun a j => retain a j ∧ fitted a) := by
  obtain ⟨R₀, C, hR₀, hC, hwindow⟩ := eventually_walkScoreMeasure_translated_window (B := B) S
  refine ⟨R₀, C, hR₀, hC, ?_⟩
  intro i R r₀ p Y D A h L N hR Z y z retain
  exact hwindow (T := W.table) hR Z y z retain (fun a _ => stationary_entry_mass_le W a)

end FittedMixture

end QG.Scalar.Microscopic.PhysicalShiftedWindow
