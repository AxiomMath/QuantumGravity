import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialChain
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialLocal
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcEnergyVelocity
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcFlux
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialFluxPair
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialTranslate

/-! Conservation of the full signed scalar and spatial flux on the chosen arc. -/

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

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry.Dirichlet (vectorField_pair_skew spatialAxis)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private high_live_uniform_date from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {U₁ Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

include windows hRate hW hG

/-- The same first variation used for the moving displacement
differentiates both the scalar along the solution and the scalar on
each spatial orbit. Both signs of the duration are allowed. -/
theorem broad_trial_conserved (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (h : HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q) :
    ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      broadTrialEnergy S trial (L n) (y n s) = broadTrialEnergy S trial (L n) (y n 0) ∧
        flux (y n s) = flux (y n 0) := by
  let G (n : ℕ) (s : ℝ) := y n s + (-Complex.I) • toAmp c (g n s)
  have hLocal : ∀ᶠ n in atTop, ∀ s,
      BroadTrialLocal c (broadTrialEnergy S trial (L n)) (toAmp c (y n s)) :=
    high_live_uniform_date fun s => broad_trial_local S trial windows hRate hW hG hs (arc.entry s)
  obtain ⟨_,_,_,hAt,_,_⟩ := broad_arc_dynamics S trial hs hG hFloor hLive arc h
  filter_upwards [arc.path,arc.continuous,arc.equation,h.arc_line arc.equation,
    hAt,hLocal,broad_trial_translate S trial hs hFloor hLive,hs.1.eventually_gt_atTop 0]
    with n hp hc he hJet hF hNear hTranslate hl
  let H := broadTrialEnergy S trial (L n)
  have hy (s : ℝ) : SmoothEnergy (y n s) := (hp s).1
  have hf (s : ℝ) : Amplitude (toAmp c (y n s)) := (hp s).2.1
  have hw (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (toAmp c (y n s))) :=
    (arc.entry (fun _ => s)).input.weighted n m
  have hg (s : ℝ) (hs : s ∈ uIcc 0 t) : BroadTrialGradient c H (y n s) (G n s) :=
    (hF s hs).2
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun r => coordinates 0 (y n r))
      (coordinates 0 (vectorField (G n s))) s := by
    obtain ⟨_,hD⟩ := hJet s hs
    exact broad_arc_energy_velocity hl hy hf hw hD (he s hs)
  have hz (s : ℝ) (hs : s ∈ uIcc 0 t) : ∀ j, (pairAmp (G n s) (spatialAxis j (y n s))).re = 0 := by
    refine broad_trial_flux_pair (H := H) (hy s) (hf s) (hw s)
      (hTranslate _ (hy s) (hf s) (hw s) (hp s).2.2) ?_
    intro f v h₀ hfv hfw hfc hv hvw hdf
    exact broad_trial_chain S trial (y := f) (q := 0) (by rw [h₀]; exact hy s)
      (by rw [h₀]; exact hNear s) (by rw [h₀]; exact hg s hs) hfv hfw hfc hv hvw hdf
  have hFlux := broad_arc_flux hy (fun s hs => (hg s hs).1) hd hz
  have hZero (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => H (y n r)) 0 (uIcc 0 t) s := by
    obtain ⟨_,hD⟩ := hJet s hs
    obtain ⟨v,hv,hvw,heq⟩ := broad_signed_direction c (hy s) (hf s) hD.valid hD.weighted
    have hd' := hd s hs
    change toEnergy c v = vectorField (G n s) at heq
    rw [← heq] at hd'
    have hE := broad_trial_chain S trial (y := y n) (hy s) (hNear s) (hg s hs)
      hf hw (fun m => (hc.2 m).continuousAt) hv hvw hd'
    have hSkew : 2 * (pairAmp (G n s) (vectorField (G n s))).re = 0 := by
      linarith only [vectorField_pair_skew (G n s) (G n s)]
    rw [heq,hSkew] at hE
    exact hE.hasDerivWithinAt
  intro s hs
  refine ⟨?_,hFlux s hs⟩
  have hBarrier := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => 0) hZero (fun _ _ => by simp) left_mem_uIcc hs
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using hBarrier

end QG.Scalar.Dynamics.Radiation
