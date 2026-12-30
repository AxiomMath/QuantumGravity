import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadRestrictedNorm
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadRestrictedWeight
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadSignedSoftPair
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialSoftBand
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds

/-! The signed trial arc preserves the weighted mass below the incoming tapers. -/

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

open MeasureTheory
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private flight_pair from QG.Scalar.Fields.Returns.Closing.RareReturnFreeWait
open private flight_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {U₁ Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

include windows hRate hW hG

/-- On any measurable part of the soft band, a local phase change
preserves the interaction. Applying the equation in the free frame
gives equality of the restricted norm measures at both endpoints. -/
theorem broad_trial_soft (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (h : HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q) :
    ∀ᶠ n in atTop, let V := {k : Space3 | ‖k‖ < (L n)^(-1/16:ℝ)}
      normAmp (V.indicator (weightAmp (labelWeight 0) (toAmp c (y n t)))) =
        normAmp (V.indicator (weightAmp (labelWeight 0) (freeFlight t (x n)))) := by
  let F (n : ℕ) (s : ℝ) := freeFlight (t-s) (toAmp c (y n s))
  let D (n : ℕ) (s : ℝ) := freeFlight (t-s) ((-1/c.hbar) • g n s)
  obtain ⟨hF,hStart,_,_,hDeriv,_⟩ := broad_arc_dynamics S trial hs hG hFloor hLive arc h
  have hy := (arc.entry (fun _ => t)).input
  have hz := broad_input_flight hx.input t
  filter_upwards [broad_trial_soft_band S trial windows hRate hW hs hx hFloor hLive,
    hs.1.eventually_gt_atTop 0,arc.equation,hF,hStart,hDeriv] with n hBand hl he hf h₀ hd
  intro V
  have hV : MeasurableSet V := measurableSet_Iio.preimage measurable_norm
  refine broad_restricted_weight hV (hy.valid n) (hz.valid n) (hy.weighted n 0)
    (hz.weighted n 0) ?_
  intro R hR hSub
  have hPair (s : ℝ) (hs : s ∈ uIcc 0 t) : (pairAmp (D n s) (R.indicator (F n s))).re = 0 := by
    have hx' := (arc.entry (fun _ => s)).input
    have hp := broad_signed_soft_pair S.design trial.stages hl hBand
      (hx'.valid n) (hx'.weighted n) (he s hs).2.1 R hR hSub
    dsimp only [F,D]
    rw [← flight_indicator,flight_pair]
    change (pairAmp (((-1/c.hbar:ℝ) : ℂ) • g n s) (R.indicator (toAmp c (y n s)))).re = 0
    rw [pair_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_im,hp]
    ring
  have hNorm := broad_restricted_norm (F := F n) (D := D n) hR hf
    (fun s hs => ⟨(hd s hs).1,(hd s hs).2.1⟩) hPair
  have hEnd : F n t = toAmp c (y n t) := by
    simp only [F,sub_self,freeFlight_zero]
  rw [hEnd] at hNorm
  refine hNorm.trans (normAmp_congr ?_)
  filter_upwards [h₀] with k hk
  by_cases hmem : k ∈ R
  · simpa only [indicator_of_mem hmem] using hk
  rw [indicator_of_notMem hmem,indicator_of_notMem hmem]

end QG.Scalar.Dynamics.Radiation
