import QG.Scalar.Dynamics.Radiation.Trials.BroadFrameResponse
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadFrameWeight
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadRestrictedPrice
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHighIncrement
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadFromResponse
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcInput

/-! Use the weighted response step at the same registered radial unitary. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Witness QG.Approximation Canonical Einstein

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    {L b : ℕ → ℝ} {x y v : ℕ → Amp} {u : Amp} {t δ a : ℝ}
    {W : Canonical.RadialDelay.Windows}

set_option backward.isDefEq.respectTransparency false in
/-- A leading comparison in any outgoing frame fixes the order-zero
response on the chosen signed motion. Below the detector range use
the exact soft measure. Above it use the power saving on frame distance. -/
theorem broad_frame_active (hs : SmallSignal L b)
    (hb : subpower atTop L (fun n => |b n|⁻¹) 0) (hδ : 0 < δ) (ha : 0 < a)
    (hx : BroadShareExpansion c W δ a L b x u v) (hy : BroadEntry c L b y)
    (motion : BroadMotion (D.final F p o) completedSectors L
      (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => pulseRadialWait (D.factors F p o) (L n*t)))
    (hLow : ∀ᶠ n in atTop, let V := {k : Space3 | ‖k‖ < (L n)^(-1/16:ℝ)}
      normAmp (V.indicator (weightAmp (labelWeight 0) (y n))) =
        normAmp (V.indicator (weightAmp (labelWeight 0) (freeFlight t (x n)))))
    (hInverse : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      let v := ((b n)^2)⁻¹ • (y n - freeFlight t (x n))
      Amplitude (toAmp c v) ∧ normAmp (toAmp c v) ≤ C)
    (hEnergy : ∀ m, ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      xNorm m (toEnergy c (((b n)^2)⁻¹ • (y n - freeFlight t (x n)))) ≤ C)
    {P : (ℕ → Amp) → Prop}
    (response : ResponseHighWait (X := base c) D.e W δ a (D.factors F p o) completedSectors L b P x u t) :
    BroadActiveWait D.e (lateShear c) W δ a (D.factors F p o) completedSectors L b
      (fun _ => True) x u t := by
  obtain ⟨z,_,hzI,⟨U,hU⟩,hzStep,hCoeff⟩ := response
  have hz := broad_high_entry hs hδ ha hx.entry hzI hzStep
  obtain ⟨V,hV⟩ := motion.1
  have hBand := broad_transfer_band (c := c) (a := broadFrameLabel c L x)
    (U := fun n => pulseRadialWait (D.factors F p o) (L n*t)) hs.1
    hy.input.valid hz.input.valid ⟨V,hV.graph,hV.price⟩ ⟨U,hU.graph,hU.price⟩
  have hDiff := broad_input_sub hy.input hz.input
  have hHigh := broad_frame_weight_high hs hb hDiff.valid (fun n => hDiff.weighted n 0) hBand
  have hFree := hx.flight t
  have hyStep := broad_input_sub hy.input hFree.entry.input
  have hir := broad_restricted_price hs.1 (broad_share_cost W δ a L b) hFree.linear
    hFree.first hyStep hzStep hLow hHigh
  have hne : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hStep := broad_arc_input hne hyStep hir hEnergy
  refine broad_active_from_response (Y := D.final F p o) (e := D.e) (W := W)
    (δ := δ) (a := a) (S := completedSectors) (f := D.factors F p o) (T := t)
    (x := x) (y := y) (u := u) hy motion hStep hInverse hEnergy ?_
  have hSmall : ∀ᶠ n in atTop, |b n| ≤ 1 := by
    have h₀ : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
    exact h₀.eventually_le_const zero_lt_one
  have hzFree := broad_input_sub hz.input hFree.entry.input
  exact broad_frame_response hs.1 hb (broad_input_mono hyStep hSmall)
    (broad_input_mono hzFree hSmall) hBand hCoeff

end QG.Scalar.Dynamics.Radiation
