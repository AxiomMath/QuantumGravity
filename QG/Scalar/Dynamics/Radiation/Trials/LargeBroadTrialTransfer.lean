import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialClock
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadRoundCut
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadRoundTransfer

/-! Transfer the registered radial comparison to the trial clock. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Witness QG.Approximation Canonical Scattering Fields
open RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "ops" => RadialRegistration.operating S.core o

/-- The rounded comparison uses the trial clock fixed before choosing
the registered cut and operating data. -/
theorem broad_trial_transfer (rad : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core rad) {L b : ℕ → ℝ} {x y : ℕ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hd : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n * xNorm 0 (toEnergy c (x n))^2)
    (T : ℝ) (h : BroadTransfer (D.final F p ops) completedSectors L
      (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => pulseRadialWait (D.factors F p ops) (L n*T))) :
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => broadTrialClock S (L n*T)) := by
  let R := newtonSelectedRadial S D F p o rad hr
  obtain ⟨hFlat,_,hPulse⟩ := newton_selected_radial S D F p o rad hr
  have hFit : R.upper.fit.flat = S.fit.flat := hFlat.trans (congrArg UpperClock.Fit.flat hU)
  have hClock : broadRoundClock c R.M R.upper.fit.flat R.pulse.apply = broadTrialClock S := by
    unfold broadTrialClock
    exact congrArg₂ (broadRoundClock c S.mesh) hFit hPulse
  have hInv : ScalarModel.GraphControl (D.final F p ops).F.energy (D.factors F p ops).radial.symm :=
    F.radial.backward
  have hDiff := broad_round_cut R hInv L T
  rw [hClock] at hDiff
  have hLabels := (hx.labels hs.1 (tendsto_nhds_of_tendsto_nhdsWithin hs.2) S.design.windows).1
  obtain ⟨V,hV⟩ := h
  exact broad_round_transfer hs.1 hLabels hd _ _ hDiff ⟨V,hV.graph,hV.price⟩

end QG.Scalar.Dynamics.Radiation
