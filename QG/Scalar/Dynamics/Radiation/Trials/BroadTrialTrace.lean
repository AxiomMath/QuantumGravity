import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadQuantumIter
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTraceLetters
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTraceColours
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTraceDetection
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialClock
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePath
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator

/-! A fixed family of detector tests before choosing the upper comparison frame. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open private response_stone_continuous from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private closing_clock_free_continuous from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockGenerator
open private lowerClock_freeUnitary from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

variable {c : Constants} {B : CollisionData} (S : RadialRegistration.Selection c B)
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c}

/-- The reached family is closed under all actual letters. For a radial wait
it suffices to transport the entrance to the exit by the rounded clock. -/
structure BroadTrialReach (Z : Choice c C 25 η j₀ S.design.windows) (δ : ℝ)
    (P : (ℕ → ℝ) → (ℕ → Amp) → Prop) : Prop where
  detection : BroadDetection c S.design.windows P
  arcs : BroadReachArcs C Z.window δ S.blocks.a P
  pass : ∀ {L b}, SmallSignal L b → BroadReachPass C Z.window δ S.blocks.a L b (fun φ => P (L ∘ φ))
  zero : ∀ {L}, Tendsto L atTop atTop → P L 0
  impulse : ∀ {L b x z}, SmallSignal L b → P L x → BroadEntry c L b x →
    Annular (amplitude c.hbar z) → P L (broadKick (lateShear c) L b z x)
  flight : ∀ {L b x}, Tendsto L atTop atTop → P L x → BroadEntry c L b x → ∀ T : ℝ,
    P L (fun n => freeFlight T (x n))
  wait : ∀ {L x y}, Tendsto L atTop atTop → P L x → ∀ T : ℝ,
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L y)
      (fun n => broadTrialClock S (L n*T)) → P L y

/-- Iterate the physical flows on the vacuum. Each fixed meeting window
sees a totally bounded set of columns. Detection uses the leading
comparison between the original and the current moving frame. -/
theorem broad_trial_reach (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    (hF : NewtonLocalRotation Z motion)
    (pay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) :
    ∃ P, BroadTrialReach S Z δ P := by
  let raw := fun i j => (broadRawGroup Y true i j).flow
  let V := fun (i : Bool) (_ : ℕ) =>
    if i then broadTrialClock S else lowerClock_freeUnitary (base c)
  have hc (i : Bool) (j : ℕ) (v : completedHilbert.E) :
      Continuous (fun t => V i j t v) := by
    cases i
    · exact closing_clock_free_continuous (x := base c) v
    · exact broad_round_continuous c S.mesh S.fit.flat
        (delayCanonicalPulse S.core.fullSignedPackets B S.design (trialPhysicalLogCutoff c)).apply v
  obtain ⟨A,H,hA,cover,start,comp,kick,flow⟩ := broad_quantum_iter c raw V
    (fun i j => response_stone_continuous (broadRawGroup Y true i j).stone) hc
  obtain ⟨arcs,pass⟩ := broad_trace_colours (H := H) Y hF pay hδ S.fit.region.a_pos comp
    (by
      intro L v hL hv j t ht i
      exact (flow hL hv (j := j) (t := t) ht i).1)
  have atDate {L v} (hL : Tendsto L atTop atTop) (hv : H L v) (T : ℝ) (i : Bool) :
      H L (fun n => V i 0 (L n*T) (v n)) := by
    have date : ∀ᶠ n in atTop, c.mass*r 0 ≤ 8*L n ∧ |L n*T| ≤ (L n)^2 := by
      filter_upwards [hL.eventually_ge_atTop (c.mass*r 0),hL.eventually_ge_atTop |T|]
        with n hm ht
      have hl := (abs_nonneg _).trans ht
      rw [abs_mul,abs_of_nonneg hl,pow_two]
      exact ⟨by linarith only [hm,hl],mul_le_mul_of_nonneg_left ht hl⟩
    exact (flow hL hv (j := fun _ => 0) (t := fun n => L n*T) date i).2
  refine ⟨BroadTrace c H,broad_trace_detection hA (fun hv _ => cover hv),arcs,pass,?_,?_,?_,?_⟩
  · intro L hL
    refine ⟨fun _ => LinearIsometryEquiv.refl ℂ completedHilbert.E,?_,start hL⟩
    rw [broad_frame_zero]
    exact BroadTransfer.refl (x := base c) completedSectors hL 0
  · intro L b x z hs hp hx hz
    exact hp.push hs.1 (hx.trace_kick hs z hz) (fun hv => kick hs hv z)
  · intro L b x hL hp hx t
    exact hp.push hL (hx.trace_flight hL t) (fun hv => atDate hL hv t false)
  · intro L x y hL hp t h
    exact hp.push hL h (fun hv => atDate hL hv t true)

end QG.Scalar.Dynamics.Radiation
