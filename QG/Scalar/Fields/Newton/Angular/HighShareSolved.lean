import QG.Scalar.Fields.Newton.Angular.HighShareBank
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
import QG.Scalar.Dynamics.Radiation.Trials.BroadResponseRay

/-! The physical gradient limit at each moving date of the solved
wait. The scale is positive even for alternating incident signs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open Boson Recognition
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

private abbrev E := ↥freeSpace
open QG.Scalar.Dynamics.Radiation
open private highStrongFree_smul from QG.Scalar.Fields.Newton.Angular.HighShareDensity
open private strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    (hW : TrialOnsets S.design.windows)
    {L b : ℕ → ℝ} {w : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hs : SmallSignal L b) (hw : BroadEntry c L b w)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (w n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (w n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (w n) τ (y n) (z n) (grad n))

include ha hWide hAngular hW hs hw hFloor hLive hArc

/-- The exact nonzero-profile test in the rotating-frame response,
including arbitrary moving dates of the clamped solution. -/
theorem high_solved_gradient {δ : ℝ} (hδ : 0 < δ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (s : ℕ → ℝ) :
    let p n := newtonPoint (z (φ n) (s n))
    let V n : E → ℝ := if hl : 0 < L n then highBank S trial hl (B n) else 0
    ∀ q : E, 0 < weakNorm q →
      Tendsto (fun n => |b (φ n)|⁻¹ • p n) atTop (𝓝 q) →
      Tendsto (fun n => weakNorm (((|b (φ n)|)^2)⁻¹ • newtonGradient (V (φ n)) (p n) -
        (1 - broadShare S.design.windows δ S.blocks.a (L (φ n)) |b (φ n)|) •
          broadResponseJet c q)) atTop (𝓝 0) := by
  intro p V q hq hLim
  let ρ n := |b (φ n)|
  let v n := (ρ n)⁻¹ • p n
  have hφt := hφ.tendsto_atTop
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hρ : ∀ᶠ n in atTop, ρ n ≠ 0 := by
    filter_upwards [hφt.eventually (show ∀ᶠ m in atTop, b m ≠ 0 from
      hs.2.eventually self_mem_nhdsWithin)] with n hn
    exact abs_ne_zero.mpr hn
  have ht : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, Function.comp_apply, abs_zero] using (hb.comp hφt).abs
  have he (n : ℕ) (hn : ρ n ≠ 0) : ρ n • v n = p n := smul_inv_smul₀ hn _
  have hC : ∀ᶠ n in atTop, let d := L (φ n)*xNorm 0 (toEnergy c (w (φ n)))^2
      L (φ n) * strongFree (ρ n • v n) ∈ Icc (31/32*d) (33/32*d) := by
    filter_upwards [hφt.eventually hArc,hρ] with n h hn
    obtain ⟨_,arc⟩ := h
    intro d
    have h₂ := (arc.labels (s n)).1 2
    rw [he n hn,strongFree_weakNorm]
    dsimp only [p]
    rw [newton_point_eq h₂,weakNorm_physical h₂]
    simpa only [d,xNorm_zero_eq_normAmp] using arc.collar (s n)
  have hV : ∀ᶠ n in atTop, ∃ hl : 0 < L (φ n), V (φ n) = highBank S trial hl (B (φ n)) :=
    (hs.1.comp hφt).eventually_gt_atTop 0 |>.mono fun n hn => ⟨hn,dite_eq_left hn⟩
  have hG := high_share_bank S trial ha hWide hAngular hW
    (L := L ∘ φ) (ρ := ρ) (w := w ∘ φ) (B := B ∘ φ) (v := v)
    (hs.1.comp hφt) ((high_live_energy_tendsto c hw.input hb 0).comp hφt)
    (hφt.eventually hFloor) (hφt.eventually hLive) hq hLim hρ ht hC hδ (V := V ∘ φ) hV
  have hJet : highQuadratic c q = broadResponseJet c q := by
    norm_num [highQuadratic,broadResponseJet,Nat.factorial]
  apply hG.congr'
  filter_upwards [hρ] with n hn
  rw [he n hn,hJet]
  rfl

end QG.Scalar.Fields
