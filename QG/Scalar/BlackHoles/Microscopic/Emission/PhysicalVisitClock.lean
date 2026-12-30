import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitAsymptotic

/-! Opening-relative times, compact bounds and the original rounded counts. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open MainMassReference MainMassFlight PhysicalShiftedWindow
open private period_div_timeScale from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCutCenter
open private lastBlock_time_le_noise from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCutFit

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- The unrounded, clamped opening-relative time in the finite flight units. -/
def visitElapsed (P : Opening B s) (R u y : ℝ) : ℝ :=
  max (R ^ 3 * y - u - opens s) 0 / visitTimeScale P

private theorem visitTimeScale_pos (P : Opening B s) (hM : 0 < s.2.1) :
    0 < visitTimeScale P := by
  have hε : 0 < P.d.ε := P.d.allowed.2.2.2.2.2.1.1
  unfold visitTimeScale
  positivity

/-- Rounding costs strictly less than one physical step at every date,
including dates at or before the opening. -/
theorem stepAt_time_bounds (P : Opening B s) (R u y : ℝ)
    (hM : 0 < s.2.1) (hL : 0 < length₂ s) :
    visitElapsed P R u y - physicalStep s < (stepAt P R u y : ℝ) * physicalStep s ∧
    (stepAt P R u y : ℝ) * physicalStep s ≤ visitElapsed P R u y := by
  let age := max (R ^ 3 * y - u - opens s) 0
  have hscale := visitTimeScale_pos P hM
  have hstep := physicalStep_pos hM hL
  have hperiod : 0 < period P.d := by
    rw [← period_div_timeScale P hM, lt_div_iff₀ hscale, zero_mul] at hstep
    exact hstep
  have hq : 0 ≤ age / period P.d := div_nonneg (le_max_right _ _) hperiod.le
  have hconvert (t : ℝ) : t * physicalStep s = t * period P.d / visitTimeScale P := by
    rw [← period_div_timeScale P hM, mul_div_assoc]
  constructor
  · have h := (div_lt_iff₀ hperiod).mp (Nat.lt_floor_add_one (age / period P.d))
    rw [add_mul] at h
    change visitElapsed P R u y - physicalStep s < (⌊age / period P.d⌋₊ : ℝ) * physicalStep s
    rw [sub_lt_iff_lt_add, visitElapsed, hconvert, ← period_div_timeScale P hM, ← add_div]
    exact div_lt_div_of_pos_right (by simpa only [one_mul] using h) hscale
  · have h := (le_div_iff₀ hperiod).mp (Nat.floor_le hq)
    change (⌊age / period P.d⌋₊ : ℝ) * physicalStep s ≤ age / visitTimeScale P
    rw [hconvert]
    exact div_le_div_of_nonneg_right h hscale.le

/-- For a fixed duration floor, one mass threshold suffices for both
the physical step and the whole last block. -/
theorem eventually_small_visit_blocks {T : ℝ} (hT : 0 < T) :
    ∃ Mmin : ℝ, ∀ s : IdleLaw.Setting, Mmin ≤ s.2.1 →
      0 < s.2.1 ∧ 0 < length₂ s ∧
      physicalStep s ≤ T ∧ (lastBlock s : ℝ) * physicalStep s ≤ T := by
  obtain ⟨Mlog, hlog⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ))
  obtain ⟨Mnoise, hnoise⟩ := eventually_atTop.mp
    (MainMassAsymptotic.noise_tendsto_zero.eventually_le_const hT)
  refine ⟨max 1 (max Mlog Mnoise), fun s hs => ?_⟩
  have hM₁ : 1 ≤ s.2.1 := (le_max_left _ _).trans hs
  have hM := zero_lt_one.trans_le hM₁
  have hL₁ : 1 ≤ length₂ s :=
    one_le_pow₀ (hlog _ ((le_max_left _ _).trans ((le_max_right _ _).trans hs)))
  have hL := zero_lt_one.trans_le hL₁
  have hblock := (lastBlock_time_le_noise s hM₁ hL₁).trans
    (hnoise _ ((le_max_right _ _).trans ((le_max_right _ _).trans hs)))
  have hn : 1 ≤ lastBlock s := by
    apply Nat.le_floor
    exact_mod_cast Real.one_le_rpow hM₁ (by norm_num : (0 : ℝ) ≤ 4 / 5)
  have hcast : (1 : ℝ) ≤ (lastBlock s : ℝ) := by exact_mod_cast hn
  refine ⟨hM, hL, ?_, hblock⟩
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hcast (physicalStep_pos hM hL).le).trans hblock

/-- The date-independent part of the existing compact fit contract. -/
structure VisitDesignFit (S : CompactDesign) (P : Opening B s) : Prop where
  low : S.frequencyLower ≤ P.d.low
  high : P.d.high ≤ S.frequencyUpper
  x₀ : S.xLower ≤ P.d.x₀
  rateLower : S.rateLower ≤ P.d.rate
  rateUpper : P.d.rate ≤ S.rateUpper
  modes : P.d.list ⊆ S.modes
  modeCount : (P.d.list.card : ℝ) ≤ S.modeCount
  bandwidth : S.bandwidth ≤ P.d.high - P.d.low
  entryMargin : P.d.x₀ + 2 * S.margin ≤ IdleLaw.mass s P.initial / s.2.1

/-- A uniform elapsed-time window implies the literal rounded fit and
a positive duration for the full registered visit. -/
theorem cutFit_of_visitElapsed {S : CompactDesign} (P : Opening B s) (R u y : ℝ)
    {T : ℝ} (hT : 0 < T) (hM : 0 < s.2.1) (hL : 0 < length₂ s)
    (hstep : physicalStep s ≤ T) (hblock : (lastBlock s : ℝ) * physicalStep s ≤ T)
    (hdesign : VisitDesignFit S P)
    (hstart : 2 * T ≤ visitElapsed P R u y)
    (hstop : visitElapsed P R u y ≤ min S.maxTime
      (travelTime (mainMassRate P.d F) (IdleLaw.mass s P.initial / s.2.1)
        (P.d.x₀ + 2 * S.margin))) :
    CutFit S P R u y ∧ T ≤ (stepAt P R u y : ℝ) * physicalStep s := by
  let limit := min S.maxTime (travelTime (mainMassRate P.d F)
    (IdleLaw.mass s P.initial / s.2.1) (P.d.x₀ + 2 * S.margin))
  have hscale := visitTimeScale_pos P hM
  have hstep₀ := physicalStep_pos hM hL
  have hperiod : 0 < period P.d := by
    have h := hstep₀
    rwa [← period_div_timeScale P hM, lt_div_iff₀ hscale, zero_mul] at h
  obtain ⟨hround, htime⟩ := stepAt_time_bounds P R u y hM hL
  have hfloor : T ≤ (stepAt P R u y : ℝ) * physicalStep s := by
    linarith only [hround, hstart, hstep]
  have hn : lastBlock s ≤ stepAt P R u y :=
    Nat.cast_le.mp (le_of_mul_le_mul_right (hblock.trans hfloor) hstep₀)
  have hprefix : ((stepAt P R u y - lastBlock s : ℕ) : ℝ) * physicalStep s ≤ limit :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hstep₀.le).trans
      (htime.trans hstop)
  have hlimit : 0 ≤ limit := by linarith only [hT, hstart, hstop]
  obtain ⟨hlower, hupper⟩ := (stepAt_prefix_iff P R u y limit (lastBlock s)
    hperiod hstep₀ hlimit).mp ⟨hn, hprefix⟩
  exact ⟨⟨hdesign.low, hdesign.high, hdesign.x₀, hdesign.rateLower, hdesign.rateUpper,
    hdesign.modes, hdesign.modeCount, hdesign.bandwidth, hdesign.entryMargin, hlower, hupper⟩, hfloor⟩

end QG.Scalar.Microscopic.PhysicalCutCenter
