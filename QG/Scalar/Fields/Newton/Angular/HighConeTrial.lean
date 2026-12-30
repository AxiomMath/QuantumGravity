import QG.Scalar.Fields.Newton.Angular.HighConeWidth
import QG.Scalar.Fields.Newton.Angular.HighEdgeMass
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialEdge

/-! A uniform stationary-cone payment for the first edge of a chosen trial. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.BH.RegularFlow
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (xNorm_eq_of_ae)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Radiation (BroadEntry BroadTrialEdge broad_share_stage_top)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- The same block cap and width floor work for each fixed incident sequence with
small order-two energy norm and a valid canonical amplitude. -/
theorem high_cone_trial_of_small (c : Constants) :
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
        {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
        (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      S.blocks.a ≤ highConeCap c → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
      ∀ {L : ℕ → ℝ} {x : ℕ → Amp}, Tendsto L atTop atTop →
        (∀ᶠ n in atTop, let y := toEnergy c (x n)
          X 2 y ∧ xNorm 2 y ≤ Real.sqrt (c.mass * S.blocks.a) / 4) →
        (∀ᶠ n in atTop, Amplitude (toAmp c (toEnergy c (x n)))) →
        BroadTrialEdge S trial L x := by
  have hCentre := (high_cone_width c).choose_spec.2.choose_spec.2
  intro A S bits ℓ C₀ trial ha hWide L x hL hSmall hValid
  have hSize := high_cone_size ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop trial.stages.first).and
    ((trial.width.eventually_ge_atTop 1).and (hWide.and (hCentre S.blocks.a S.blocks.a_pos))))
  have hStage := (broad_share_stage_top S.design.windows).comp hL
  unfold BroadTrialEdge
  filter_upwards [hL.eventually_gt_atTop 0, hStage.eventually_ge_atTop (N : ℝ), hSmall, hValid]
    with n hLpos hStageN hSmallN hValidN
  intro f y e _ i hNear _ _ hGram
  let j := S.design.windows.stage (scale i)
  obtain ⟨hj, hℓ, hWideN, hMass⟩ := hN j (by exact_mod_cast hStageN.trans hNear.stageLower)
  have hEq : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  obtain ⟨hz, hzSize, _, hValue⟩ := high_edge_mass S trial hLpos i hGram hValidN
    (X_ae hSmallN.1 hEq.symm) ((xNorm_eq_of_ae 2 hEq).trans_le hSmallN.2) hj hℓ
  rw [hValue]
  exact hMass (trial.stages.start.trans hj) (ℓ j) hℓ (max_le_iff.mp hWideN |>.1) hz (hzSize.trans hSize)

/-- A shrinking signed strength supplies the regularity and smallness for the
first-edge payment on every broad entry. -/
theorem high_cone_trial (c : Constants) :
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
        {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
        (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      S.blocks.a ≤ highConeCap c → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
      ∀ {L b : ℕ → ℝ} {x : ℕ → Amp}, SmallSignal L b → BroadEntry c L b x →
        BroadTrialEdge S trial L x := by
  intro A S bits ℓ C₀ trial ha hWide L b x hs hx
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hSmooth := (hx.labels hs.1 hb S.design.windows).1.smooth
  have hRadius : 0 < Real.sqrt (c.mass * S.blocks.a) / 4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  have hSmall := (high_live_energy_tendsto c hx.input hb 2).eventually_le_const hRadius
  refine high_cone_trial_of_small c S trial ha hWide hs.1 ?_ (hSmooth.mono fun _ hn => hn.2)
  filter_upwards [hSmooth, hSmall] with n hn hSmallN
  exact ⟨hn.1 2, hSmallN⟩

end QG.Scalar.Fields
