import QG.Scalar.Fields.Transfers.MovingAdditiveGraph
import QG.Scalar.Fields.Operators.Translate
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily

/-! Exact displacement identities on the joint energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private weightAmp_of_bound from QG.Scalar.Integration.Calibration.WeightedAnnihilationParseval
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {c : Constants}

set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))

/-- The Weyl scalar is the full displacement correction to a Stone line. -/
theorem BroadLine.drift {f g : Amp} {R D : EndJ} (h : BroadLine c g R)
    (hf : Amplitude f) (hD : ∀ v, (D v).1 = completedSectors.displacement f v.1) :
    R * D = D * (R + ((2 * (pairAmp f g).im : ℝ) : ℂ) • 1) := by
  obtain ⟨X,hX,hR⟩ := h.action
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (R (D v)).1 = (D ((R + ((2 * (pairAmp f g).im : ℝ) : ℂ) • 1) v)).1
  have hGraph := weyl_graph (W := completedSectors.displacement)
    (fun ha hb u => completedSectors.displacement_mul ha hb u)
    completedSectors.displacement_zero hX h.amplitude hf (hR v)
  rw [← hD v] at hGraph
  rw [hD]
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Complex.coe_smul] using
    graphUnique (hR (D v)) hGraph

/-- The displaced additive charge gains one Stone line and its scalar mean. -/
theorem BroadCharge.drift {f g : Amp} {l B t : ℝ} {A R D U : EndJ}
    (h : BroadCharge c l B t g A R) (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f))
    (hD : ∀ v, (D v).1 = completedSectors.displacement f v.1)
    (hU : BroadLine c (Complex.I • weightAmp (newtonChargeWeight c l B t) f) U) :
    A * D = D * (A + U +
      (((pairAmp f (Complex.I • weightAmp (newtonChargeWeight c l B t) f)).im : ℝ) : ℂ) • 1) := by
  let w := newtonChargeWeight c l B t
  have hMeas := newtonChargeWeight_measurable c l B t
  have hCap := newtonChargeWeight_abs_le_cap c l B t
  have hWeight : Amplitude (weightAmp w f) :=
    weightAmp_of_bound hf hMeas (sq_nonneg (l*t)) hCap
  have hWeight₁ : Amplitude (weightAmp w (weightAmp (labelWeight 1) f)) :=
    weightAmp_of_bound (hw 1) hMeas (sq_nonneg (l*t)) hCap
  have hMean : (pairAmp f (Complex.I • weightAmp w f)).im = (pairAmp f (weightAmp w f)).re := by
    rw [pair_smul_right]
    simp [Complex.mul_im]
  obtain ⟨X,hX,hLine⟩ := hU.action
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (A (D v)).1 = (D ((A + U +
    (((pairAmp f (Complex.I • weightAmp w f)).im : ℝ) : ℂ) • 1) v)).1
  have hz := movingCorePower_graph (completedSectors.fock c.hbar).energy 1
    (newtonJointToFree completedSectors c v)
  rw [Nat.cast_one] at hz
  have hGraph := sharpAdditiveObservable_graph_displacement c.quantum completedSectors
    hMeas hf (hw 1) hWeight hWeight₁ hX (v := v.1) hz (h.graph v) (hLine v)
  rw [← hD v] at hGraph
  rw [hD, hMean]
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Submodule.coe_add, Submodule.coe_smul_of_tower, Complex.coe_smul] using
    graphUnique (h.graph (D v)) hGraph

end QG.Scalar.Dynamics.Radiation
