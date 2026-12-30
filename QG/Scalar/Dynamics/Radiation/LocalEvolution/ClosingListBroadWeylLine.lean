import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Fields.Newton.Spin.NewtonSpinDrift
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicStone
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! Weyl displacements and ordinary Stone lines on the joint energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open private ordinaryStone_exists weightAmp_real_smul
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "CoreJ(" c ")" => movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1)
local notation "EndJ(" c ")" => Module.End ℂ CoreJ(c)

/-- The ordinary displacement restricts to an endomorphism of the joint core. -/
theorem broad_joint_drift (c : Constants) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    ∃ D : EndJ(c), ∀ v, (D v).1 = completedSectors.displacement f v.1 := by
  have hCore (v : CoreJ(c)) : completedSectors.displacement f v.1 ∈ CoreJ(c) := by
    simpa only [one_smul] using newton_spin_drift completedSectors c.quantum hf hw 1 v
  let D := (completedSectors.displacement f).toLinearEquiv.toLinearMap
  exact ⟨D.restrict (fun v hv => hCore ⟨v, hv⟩), fun _ => rfl⟩

/-- The ordinary Stone generator of a weighted amplitude acts on the joint core. -/
theorem broad_joint_line (c : Constants) {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    ∃ R : EndJ(c), BroadLine c f R := by
  obtain ⟨_, _, hLine⟩ := newton_joint_stone completedSectors c
  obtain ⟨X, R, hX, hR, _⟩ := hLine hf hw
  exact ⟨R, hf, hw, X, hX, hR⟩

namespace BroadLine

variable {c : Constants}

theorem zero (c : Constants) : BroadLine c 0 0 := by
  obtain ⟨X, hX⟩ := ordinaryStone_exists completedSectors zero_amplitude
  refine ⟨zero_amplitude, ?_, X, hX, ?_⟩
  · intro m
    have hZero : weightAmp (labelWeight m) 0 = 0 := by
      funext k
      exact smul_zero _
    rw [hZero]
    exact zero_amplitude
  · intro v
    apply (hX.2 _ _).mp
    simpa only [smul_zero, completedSectors.displacement_zero, LinearMap.zero_apply,
      Submodule.coe_zero] using hasDerivAt_const (0 : ℝ) v.1

theorem add {f g : Amp} {R S : EndJ(c)} (h : BroadLine c f R) (g' : BroadLine c g S) :
    BroadLine c (f + g) (R + S) := by
  have hAmp := amplitude_add h.amplitude g'.amplitude
  obtain ⟨X, hX, hR⟩ := h.action
  obtain ⟨Y, hY, hS⟩ := g'.action
  obtain ⟨Z, hZ⟩ := ordinaryStone_exists completedSectors hAmp
  refine ⟨hAmp, ?_, Z, hZ, ?_⟩
  · intro m
    rw [weighted_amp_add]
    exact amplitude_add (h.weighted m) (g'.weighted m)
  · intro v
    simpa only [LinearMap.add_apply, Submodule.coe_add] using
      ordinary_graph_add completedSectors h.amplitude g'.amplitude hX hY hZ (hR v) (hS v)

theorem smul {f : Amp} {R : EndJ(c)} (h : BroadLine c f R) (a : ℝ) :
    BroadLine c (a • f) ((a : ℂ) • R) := by
  have hAmp := line_valid h.amplitude a
  obtain ⟨X, hX, hR⟩ := h.action
  obtain ⟨Y, hY⟩ := ordinaryStone_exists completedSectors hAmp
  refine ⟨hAmp, ?_, Y, hY, ?_⟩
  · intro m
    rw [weightAmp_real_smul]
    exact line_valid (h.weighted m) a
  · intro v
    rw [LinearMap.smul_apply, Submodule.coe_smul, Complex.coe_smul]
    exact ordinary_graph_real_smul completedSectors a hX hY (hR v)

end BroadLine
end QG.Scalar.Dynamics.Radiation
