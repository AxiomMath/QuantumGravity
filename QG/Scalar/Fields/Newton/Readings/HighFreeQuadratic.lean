import QG.Scalar.Fields.Newton.Readings.HighFreeJoint
import QG.Scalar.Fields.Newton.Readings.HighQuadratic
import QG.Scalar.Fields.Newton.Readings.HighReadJoint

/-! The free generator has zero imaginary form on both energy scales. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private read_additive_joint_im from QG.Scalar.Fields.Newton.Readings.NewtonReadInsert
open private high_read_free_im from QG.Scalar.Fields.Newton.Readings.HighReadJoint
open private broad_regular_mono from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "Joint[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1
set_option quotPrecheck false in
local notation "Energy[" c "]" => (completedSectors.fock (Constants.hbar c)).energy

private theorem high_free_imaginary (c : Constants) (p : ℕ) (G : Spectrum completedHilbert)
    (hG : G = Joint[c] ∨ G = Energy[c]) : BroadImaginary Joint[c] G p (highFreeEnergy c) 0 := by
  intro _ v _ y z _ hz
  let ω (k : Space3) := c.hbar * ‖k‖
  have hω : Measurable ω := measurable_const.mul measurable_norm
  let A := sharpAdditiveObservable ω hω
  have hFree : ScalarModel.Graph (Energy[c]).operator v.val (highFreeEnergy c v).val :=
    high_free_energy_graph c v
  have hRead : ScalarModel.Graph (Spectrum.operator (A.spectral completedSectors)) v.val (highFreeEnergy c v).val := by
    apply (A.spectral_graph completedSectors freqMeas _ _).mpr
    simpa only [freeTotal_time, A, sharpAdditiveObservable, ω] using
      (completedSectors.energy_graph freqMeas _ _).mp hFree
  rcases hG with rfl | rfl
  · rw [read_additive_joint_im completedSectors c hω _ hz hRead, abs_zero, zero_mul]
  · rw [high_read_free_im completedSectors c hω _ hz hRead, abs_zero, zero_mul]

/-- The constant free generator has a one-order graph bound and no
imaginary contribution on either the joint or the free scale. -/
theorem high_free_quadratic (c : Constants) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (I : Set ℝ) :
    HighQuadratic c I L (fun _ _ => highFreeEnergy c) := by
  have hSymm := broad_graph_symmetric (high_free_energy_graph c)
  have hRegular : BroadRegular Joint[c] I 1 (fun _ => highFreeEnergy c) :=
    ⟨fun _ => continuousOn_const, fun m => ⟨1, zero_le_one, fun _ _ => high_free_energy_bound c m⟩⟩
  have hRegular₃ := broad_regular_mono (completedSectors.joint_nonnegative c.quantum zero_le_one)
    (by decide : 1 ≤ 3) hRegular
  refine ⟨Eventually.of_forall fun _ => ⟨fun _ _ => hSymm, hRegular₃.1, hRegular₃.2, ?_⟩, ?_⟩
  · intro p _
    exact ⟨0, le_rfl, fun _ _ => high_free_imaginary c p Joint[c] (Or.inl rfl)⟩
  · intro p _
    exact ⟨fun _ => 0, high_subpower_const (Real.tendsto_log_atTop.comp hL) 0,
      Eventually.of_forall fun _ _ _ G hG => high_free_imaginary c p G hG⟩

end QG.Scalar.Fields
