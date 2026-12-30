import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadStone
import QG.Scalar.Fields.Newton.Profiles.NewtonChargeColumns

/-! Construction of the two charge columns at a fitted centre. Only the
velocity of the displacement has to carry the singular Stone label weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

theorem broad_insertion (c : Constants) {L : ℝ} (hL : 1 ≤ L)
    (B t : ℝ) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    Nonempty (NewtonProfileInsertion completedSectors c L B t (toAmp c y)) := by
  obtain ⟨_,_,hAdd⟩ := newton_charge_columns completedSectors c 0
  have hZero (j : ℕ) : Amplitude (weightAmp (labelWeight j) 0) := by
    rw [show weightAmp (labelWeight j) 0 = 0 by ext k i; simp [weightAmp]]
    exact zero_amplitude
  obtain ⟨A,_,_,_,ha,_,_⟩ := hAdd hL B t zero_amplitude hZero
  obtain ⟨_,_,hStone⟩ := broad_velocity_stone c
  obtain ⟨G,T,hG,hT,_⟩ := hStone (broad_charge_label c 0 hy hf L B t).1
    (fun k => (broad_charge_label c k hy hf L B t).2.1)
  exact ⟨A,T,G,hG,ha,hT⟩

end QG.Scalar.Dynamics.Radiation
