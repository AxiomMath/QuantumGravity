import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialGradient
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! The physical affine line gives a continuous curve in every weighted label norm. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private amplitude_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

theorem broad_trial_affine (c : Constants) {y v : Amp} (hf : Amplitude (toAmp c y))
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c y)))
    (hv : Amplitude v) (hvW : ∀ m, Amplitude (weightAmp (labelWeight m) v)) :
    let z (t : ℝ) := toAmp c (y + t • toEnergy c v)
    (∀ t, Amplitude (z t)) ∧ (∀ t m, Amplitude (weightAmp (labelWeight m) (z t))) ∧
    ∀ m, ContinuousAt (fun t => ampLp (weightAmp (labelWeight m) (z t))) 0 := by
  intro z
  let d := toAmp c (toEnergy c v)
  have hRound : v =ᵐ[volume] d := (toAmp_toEnergy c v).symm
  have hd : Amplitude d := amplitude_ae hv hRound
  have hdW (m : ℕ) : Amplitude (weightAmp (labelWeight m) d) :=
    amplitude_ae (hvW m) (hRound.mono fun k hk => by simp only [weightAmp, hk])
  have hLine (t : ℝ) : z t = toAmp c y + t • d := by
    funext k
    let w := (Real.sqrt (c.hbar * ‖k‖))⁻¹
    change w • (y k + t • toEnergy c v k) = w • y k + t • (w • toEnergy c v k)
    rw [smul_add, smul_comm w t]
  have hWeight (t : ℝ) (m : ℕ) : weightAmp (labelWeight m) (z t) =
      weightAmp (labelWeight m) (toAmp c y) + t • weightAmp (labelWeight m) d := by
    rw [hLine, weighted_amp_add, weightAmp_real_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro t
    rw [hLine]
    exact amplitude_add hf (line_valid hd t)
  · intro t m
    rw [hWeight]
    exact amplitude_add (hw m) (line_valid (hdW m) t)
  · intro m
    have hLp (t : ℝ) : ampLp (weightAmp (labelWeight m) (z t)) =
        ampLp (weightAmp (labelWeight m) (toAmp c y)) +
          t • ampLp (weightAmp (labelWeight m) d) := by
      rw [hWeight, ampLp_add (hw m) (line_valid (hdW m) t), ampLp_real_smul (hdW m)]
    simp_rw [hLp]
    exact continuousAt_const.add (continuousAt_id.smul continuousAt_const)

end QG.Scalar.Dynamics.Radiation
