import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceCorrectionInstalledHeadroom
import QG.Witness.Elementary

/-! Choose the physical line compression before taking a fitted path. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Witness Fields QG.Scalar.Geometry
open Canonical.BH (FittedPath native)
open NativeFractionFit (launchCentres)
open PhysicalEnergyWindow
open NativeCoherentPlane (dirPrice)
open private plane from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
open private tubeRatio_subpower_add tubeRatio_subpower_const tubeRatio_subpower_mul from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

set_option autoImplicit false

/-- The supplied energy and count caps determine diverging plateaux before
fixing the fitted path. At these plateaux the active mean has headroom,
and the installed windows satisfy the three sharp tails, the narrow
leakage bound and the sandwich estimate. -/
theorem exists_lineUniversalRoom (c : Constants) {J : ℝ} {a : Canonical.BH.Pair J}
    {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
    (D : RegisteredClockStarts a A extra) (N : ℕ) (M₀ K₀ : ℕ → ℝ)
    (hM₀ : ∀ j, 0 ≤ M₀ j) (hK₀ : ∀ j, 0 ≤ K₀ j)
    (hM₀Slow : subpower atTop r (fun j => M₀ j + 1) 0)
    (hK₀Slow : subpower atTop r (fun j => K₀ j + 1) 0) :
    let s := D.schedule N
    let x := (elementaryInputs c).witness
    ∃ (M : ℕ → ℝ) (narrow wide counts : Plateau),
      (∀ j, 0 ≤ M j) ∧ subpower atTop r (fun j => M j + 2) 0 ∧
      Tendsto narrow.edge atTop atTop ∧ Tendsto wide.edge atTop atTop ∧
      Tendsto counts.edge atTop atTop ∧
      (∀ j, M₀ j + 2 ≤ narrow.edge j ∧ M j + 2 ≤ narrow.edge j ∧
        wide.edge j = 2 * narrow.edge j ∧ K₀ j + 2 ≤ counts.edge j) ∧
      ∀ P : FittedPath s a,
        (∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R,
          Amplitude (toAmp units y) ∧ ∀ j, active R j →
            R / r j * e₀ y ≤ M₀ j ∧ (R / r j)^2 * normAmp (toAmp units y)^2 ≤ K₀ j) →
        (∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
          let f := r j • dilate (length c (r j)) (native R j y)
          Amplitude f ∧ additiveCentreMean (activeWeight c s j) f ≤ M j ∧
            R / r j * e₀ y ≤ narrow.edge j - 2 ∧ Amplitude (toAmp units y) ∧
            (R / r j)^2 * normAmp (toAmp units y)^2 ≤ counts.edge j - 2) ∧
        ∀ {g : Guard.Cut x s J} (W : Canonical.BH.Windows g), W.energy = narrow →
          ∀ᶠ R : ℝ in atTop, ∀ y ∈ launchCentres P R, ∀ j, active R j →
            ∀ {n : ℕ} {d : Fin n → Amp}, (∀ i, Amplitude (d i)) →
            ∀ z : Fin n → ℂ, dirPrice d * ‖z‖ ≤ 1/4 →
            let f := r j • dilate (length c (r j)) (native R j y)
            let E := W.activeEnergy j
            let u := x.F.D (plane f d z) x.F.o
            let T := W.energy.window E j 1
            (∀ cap ∈ ({narrow.edge j, wide.edge j - 2 * activeWeightBound s j,
              2 * wide.edge j - activeWeightBound s j} : Set ℝ),
              ‖E.P (Ioi cap) u‖ ≤ Real.exp (-(r j) / 2)) ∧
            ‖u - T u‖ ≤ Real.exp (-(r j) / 2) ∧
            ∀ K : Op x.H, ‖ev u (T * K * T) - ev u K‖ ≤ 2 * ‖K‖ * Real.exp (-(r j) / 2) := by
  intro s x
  obtain ⟨M, hM, hSlow, hMean⟩ :=
    physicalTrace_registeredCorrection_fit_mean_cap c a s (D.reference N 0)
  have hTwo : subpower atTop r (fun j => M j + 2) 0 := by
    simpa only [add_assoc, one_add_one_eq_two] using
      tubeRatio_subpower_add hSlow (tubeRatio_subpower_const 1)
  obtain ⟨hBandGrow, hBandSlow, hBandPos⟩ := s.slow s.band (by simp)
  let narrow := regularPlateau (fun j => (M₀ j + 1) + (M j + 1) + s.band j)
    (fun j => by linarith only [hM₀ j, hM j, hBandPos j])
    (tubeRatio_subpower_add (tubeRatio_subpower_add hM₀Slow hSlow) hBandSlow)
  let wide := regularPlateau (fun j => 2 * narrow.edge j)
    (fun j => mul_pos (by norm_num) (narrow.smooth j).1)
    (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) narrow.slow)
  let counts := regularPlateau (fun j => (K₀ j + 1) + 1 + s.band j)
    (fun j => by linarith only [hK₀ j, hBandPos j])
    (tubeRatio_subpower_add (tubeRatio_subpower_add hK₀Slow (tubeRatio_subpower_const 1)) hBandSlow)
  have hNarrowBand (j : ℕ) : s.band j ≤ narrow.edge j := by
    change s.band j ≤ (M₀ j + 1) + (M j + 1) + s.band j
    linarith only [hM₀ j, hM j]
  have hEdges (j : ℕ) : M₀ j + 2 ≤ narrow.edge j ∧ M j + 2 ≤ narrow.edge j ∧
      wide.edge j = 2 * narrow.edge j ∧ K₀ j + 2 ≤ counts.edge j := by
    change M₀ j + 2 ≤ (M₀ j + 1) + (M j + 1) + s.band j ∧
      M j + 2 ≤ (M₀ j + 1) + (M j + 1) + s.band j ∧
      2 * narrow.edge j = 2 * narrow.edge j ∧ K₀ j + 2 ≤ (K₀ j + 1) + 1 + s.band j
    exact ⟨by linarith only [hM j, hBandPos j], by linarith only [hM₀ j, hBandPos j],
      rfl, by linarith only [hBandPos j]⟩
  refine ⟨M, narrow, wide, counts, hM, hTwo, tendsto_atTop_mono hNarrowBand hBandGrow,
    tendsto_atTop_mono (fun j => ?_) hBandGrow, tendsto_atTop_mono (fun j => ?_) hBandGrow,
    hEdges, ?_⟩
  · change s.band j ≤ 2 * narrow.edge j
    linarith only [hNarrowBand j, (narrow.smooth j).1]
  · change s.band j ≤ (K₀ j + 1) + 1 + s.band j
    linarith only [hK₀ j]
  intro P hLaunch
  constructor
  · filter_upwards [hMean P, hLaunch] with R hMeanR hLaunchR y hy j hj f
    obtain ⟨hf, hMf⟩ := hMeanR y hy j hj
    obtain ⟨hAmp, hCaps⟩ := hLaunchR y hy
    obtain ⟨hEnergy, hCount⟩ := hCaps j hj
    exact ⟨hf, hMf, by linarith only [hEnergy, (hEdges j).1], hAmp,
      by linarith only [hCount, (hEdges j).2.2.2]⟩
  · intro g W hWN
    have hInstalled := physicalTrace_registeredCorrection_installed_headroom W wide M hM hTwo
      (fun j => by rw [hWN]; exact (hEdges j).2.1)
      (fun j => by rw [hWN, (hEdges j).2.2.1])
    have hActive := eventually_active_stage_of_eventually
      (hInstalled.mono fun _ hj _ _ => @hj)
    filter_upwards [hMean P, hActive] with R hMeanR hActiveR y hy j hj n d hd z hz f E u T
    obtain ⟨hf, hMf⟩ := hMeanR y hy j hj
    have h := hActiveR j hj hf hd hMf z hz
    exact ⟨by simpa only [hWN] using h.1, h.2⟩

end QG.Scalar.Integration.RegisteredClockBlocks
