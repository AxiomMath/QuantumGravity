import QG.Scalar.Fields.Newton.Evolution.HighIncidentMargin

/-! The remaining first-edge condition at the incident trial centre. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

set_option linter.unusedVariables false in
/-- The fixed trial must supply the first-edge lower bound on near active
scales when the relative cone defect is small. -/
def BroadTrialEdge (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∀ᶠ n in atTop,
    let f := toAmp c (toEnergy c (x n))
    let y := toEnergy c (x n)
    let e := xNorm 0 y^2
    e - ‖flux y‖ < e/100000 → ∀ i, HighNearScale S.design.windows (L n) i →
      L n*e/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*(L n*e) →
      newtonGramValue S.design S.fit.region f (L n) i ≠ 0 →
      let z := trialOrderedShellAmplitude (scale i/L n) (toEnergy c f)
      (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤
        (newtonDyadWick S.design S.blocks.a (fun j => bits j) ℓ f (L n) i 1).1

/-- The separated range and the near-edge lower bound jointly give the
incident trial margin on the live list. -/
theorem broad_trial_edge (hW : TrialOnsets S.design.windows) (ha : S.blocks.a ≤ 1)
    (hslow : ∀ᶠ j in atTop, bits j ≤ j) {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6 : ℝ) < e ∧ L n^(99/100 : ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a) (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      L n^(95/100 : ℝ) < L n*xNorm 0 y^2 - ‖L n • flux y‖)
    (hEdge : BroadTrialEdge S trial L x) :
    ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10 : ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i) := by
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hBits : Tendsto bits atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k : ℝ)] with j hj
    exact_mod_cast hj
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  filter_upwards [hs.1.eventually (high_live_margin S trial hW ha hBits hslow zero_lt_one),
    hs.1.eventually (high_separated_margin S trial hW ha hslow zero_lt_one),
    hFloor, hLive, hGap, hEdge, hs.1.eventually_ge_atTop 1, (hx.labels hs.1 hb S.design.windows).1.smooth,
    (high_live_energy_tendsto c hx.input hb 2).eventually_le_const hRadius,
    (high_live_energy_tendsto c hx.input hb 0).eventually_le_const zero_lt_one]
    with n hPay hSeparated hFloorN hLiveN hGapN hEdgeN hL hSmooth hSmall hNorm
  intro y
  let e := xNorm 0 y^2
  let d := L n * e
  have hl : 0 < L n := zero_lt_one.trans_le hL
  have hd : 0 < d := (Real.rpow_pos_of_pos hl _).trans_le hFloorN.2
  have he : e ≤ 2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2).trans (by norm_num : (1 : ℝ)^2 ≤ 2)
  have hShare : (1 : ℝ) * (broadShareStage S.design.windows (L n))^(-6 : ℝ) ≤ e := by
    rw [one_mul]
    exact hFloorN.1.le
  have hClock : L n^(99/100 : ℝ)/4 ≤ d :=
    (div_le_self (Real.rpow_nonneg hl.le _) (by norm_num : (1 : ℝ) ≤ 4)).trans hFloorN.2
  have hBand : d ∈ Icc (31/32*d) (33/32*d) := ⟨by linarith only [hd], by linarith only [hd]⟩
  have hWeighted (p : ℕ) : Amplitude (weightAmp (labelWeight p) (toAmp c y)) := by
    apply (amplitude_congr _).mpr (hx.input.weighted n p)
    exact (toAmp_toEnergy c (x n)).mono fun k hk => by simp only [weightAmp, y, hk]
  by_cases hDef : e - ‖flux y‖ < e/100000
  · have hScaledGap : L n^(94/100 : ℝ) ≤ d - ‖L n • flux y‖ :=
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (94/100 : ℝ) ≤ 95/100)).trans hGapN.le
    refine hPay (y := y) hSmooth.1 hSmooth.2 hWeighted hSmall he hShare hClock
      hScaledGap hd hBand hLiveN ?_
    intro _
    exact hEdgeN hDef
  · exact hSeparated (y := y) hSmooth.1 hSmooth.2 hWeighted hSmall he hShare hClock
      (le_of_not_gt hDef) hd hBand hLiveN

end QG.Scalar.Dynamics.Radiation
