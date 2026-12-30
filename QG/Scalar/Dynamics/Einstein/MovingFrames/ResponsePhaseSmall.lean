import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Dynamics.Einstein.MovingFrames.LabelSmooth
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentres
import QG.Scalar.Dynamics.Einstein.Rotations.RotationCuts

/-! The fitted centre phase vanishes along strengths in the short ball. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false

/-- Smallness of the final weighted labels implies smallness of the ordered centre phase. -/
theorem ResponseRotations.phase_small {c : Constants} {x : Realized c} {A : Shear c}
    {S : Sectors x.H} {U : Unitary x.H x.H} {a : TestsAtMarks} {L r b : ℕ → ℝ}
    {K : ℝ} {Y : ℕ → History → ℝ → Amp} (h : ResponseRotations x A S U a L r K Y)
    (hb : ∀ᶠ n in atTop, |b n| ≤ r n) :
    Tendsto (fun n => responseCentrePhase a Y c n (b n)) atTop (𝓝 0) := by
  have hPhase : ∀ mark ∈ a,
      Tendsto (fun n => ellPhase c mark.2 (coordinates 0 (Y n mark.1 (b n)))) atTop (𝓝 0) := by
    intro mark hm
    obtain ⟨jet, hSmall⟩ := (h.2 mark hm b hb).1 mark.1.length le_rfl
    let f (n : ℕ) := toAmp c (Y n mark.1 (b n))
    have hValid : ∀ᶠ n in atTop,
        Amplitude (f n) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (f n)) := by
      simpa only [f, List.take_length, add_zero] using jet.1.valid
    have hBound : Tendsto
        (fun n => Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (f n))) atTop (𝓝 0) := by
      simpa only [f, List.take_length, add_zero, mul_zero] using
        (hSmall 1).const_mul (Real.sqrt c.hbar)
    have hCoordinates : Tendsto (fun n => coordinates 0 (Y n mark.1 (b n))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hBound
      filter_upwards [hValid] with n hn
      obtain ⟨hX, hNorm⟩ := label_to_energy_bound c hn.1 0 (hn.2 1)
      have hEq := toEnergy_toAmp c (Y n mark.1 (b n))
      calc
        ‖coordinates 0 (Y n mark.1 (b n))‖ ≤ xNorm 0 (Y n mark.1 (b n)) :=
          coordinates_norm_le_xNorm (X_ae hX hEq)
        _ = xNorm 0 (toEnergy c (f n)) := (xNorm_congr hEq).symm
        _ ≤ _ := hNorm
    simpa only [Function.comp_def, map_zero] using
      (ellPhase c mark.2).continuous.continuousAt.tendsto.comp hCoordinates
  simpa only [responseCentrePhase, fittedResponsePhase, List.sum_map_zero] using
    tendsto_list_sum (a := fun _ => (0 : ℝ)) a hPhase

end QG.Scalar.Fields
