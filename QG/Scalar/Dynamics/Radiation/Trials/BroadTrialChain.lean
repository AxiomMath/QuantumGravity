import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialSlope
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialChord
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialAffine
import QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
import QG.Scalar.Geometry.Flow.TangentLaws

/-! A chain rule for the true signed scalar from its label-line derivatives. -/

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
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_smul)
open private high_arc_representative from QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
open private normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private tangent_coordinates_congr from QG.Scalar.Geometry.Flow.TangentLaws

private theorem broad_trial_representative (l : ℝ) (y : Amp) :
    broadTrialEnergy S trial l (toEnergy c (toAmp c y)) = broadTrialEnergy S trial l y := by
  rw [broadTrialEnergy,broadTrialEnergy,high_arc_representative,normAmp_congr (toEnergy_toAmp c y)]

/-- Differentiate the scalar on a curved solution using the actual
equation in order zero and continuity in the higher label norms. -/
theorem broad_trial_chain {l q : ℝ} {g v : Amp} {y : ℝ → Amp}
    (hy : SmoothEnergy (y q))
    (hl : BroadTrialLocal c (broadTrialEnergy S trial l) (toAmp c (y q)))
    (hg : BroadTrialGradient c (broadTrialEnergy S trial l) (y q) g)
    (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hw : ∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y s))))
    (hc : ∀ m, ContinuousAt (fun s => ampLp (weightAmp (labelWeight m) (toAmp c (y s)))) q)
    (hv : Amplitude v) (hvw : ∀ m, Amplitude (weightAmp (labelWeight m) v))
    (hd : HasDerivAt (fun s => coordinates 0 (y s)) (coordinates 0 (toEnergy c v)) q) :
    HasDerivAt (fun s => broadTrialEnergy S trial l (y s))
      (2 * (pairAmp g (toEnergy c v)).re) q := by
  obtain ⟨p,ρ,hρ,h⟩ := hl
  obtain ⟨ha,haW,haC⟩ := broad_trial_affine c (hf q) (hw q) hv hvw
  have hNear := broad_label_ball_curve (p := p) (q := q) (z := fun s => toAmp c (y s)) hρ hf hw hc
  have hLine := broad_label_ball_curve (p := p) (q := 0)
    (z := fun t => toAmp c (y q + t • toEnergy c v)) hρ ha haW haC
  simp only [zero_smul,add_zero] at hLine
  have hDate : Tendsto (fun t : ℝ => q + t) (𝓝 0) (𝓝 q) := by
    have hC : Continuous (fun t : ℝ => q + t) := by fun_prop
    simpa only [add_zero] using hC.tendsto 0
  have hX := (newton_energy_label c 0 hv (hvw 1)).1
  refine broad_trial_slope (K := 2 * Real.sqrt (Fintype.card Component))
    hd (hg.2 v hv hvw) (by simp only [zero_smul,add_zero]) ?_
  filter_upwards [hDate.eventually hNear,hLine] with t ht ht'
  have hn := broad_trial_chord h ht ht'
  rw [broad_trial_representative,broad_trial_representative,
    tangent_coordinates_congr 0 (toEnergy_toAmp c _),
    tangent_coordinates_congr 0 (toEnergy_toAmp c _),
    coordinates_add (hy 0) (x_smul _ hX),coordinates_smul _ hX] at hn
  exact hn

end QG.Scalar.Dynamics.Radiation
