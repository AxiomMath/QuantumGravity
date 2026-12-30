import QG.Canonical.SmallBranch
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

/-! The physical velocity of an imaginary configuration correction. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (x_add coordinates_add)
open private trialRotate_X from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

set_option autoImplicit false

/-- The negative radial multiplier on the real frame gives the added
velocity of the conjugate configuration in the order-two chart. -/
theorem newton_configuration_velocity {g : Amp} (hg : X 2 g) (hv : X 2 (vectorField g))
    {a b : realFrameSpace}
    (h : frameRep b =ᵐ[volume] weightedAmp (frameRep a) (fun k => -‖k‖)) :
    let v := vectorField (g - Complex.I • trialEnergyConfiguration a)
    X 2 v ∧ coordinates 2 v = coordinates 2 (vectorField g) + trialConfigurationCoordinates b := by
  intro v
  have hInput : X 2 (g - Complex.I • trialEnergyConfiguration a) :=
    (trialShearCoordinates_sub hg (trialRotate_X (trialEnergyConfiguration_X a))).1
  have hOutput := trialEnergyConfiguration_X b
  have hSumX := x_add hv hOutput
  have hSum : v =ᵐ[volume] vectorField g + trialEnergyConfiguration b := by
    filter_upwards [h] with k hk
    funext i
    have hFrame : frameRep b k i = (-‖k‖ : ℝ) • frameRep a k i := congrFun hk i
    have hConfig : configuration b k i = (-‖k‖ : ℝ) • configuration a k i := by
      by_cases hi : i = sc
      · simp only [configuration, undoScalar, ite_eq_left hi, hFrame, Complex.real_smul]
        ring
      · simp only [configuration, undoScalar, ite_eq_right hi, hFrame]
    simp only [v, vectorField, Pi.sub_apply, Pi.add_apply, trialEnergyConfiguration, weightedAmp,
      Pi.smul_apply, smul_eq_mul, hConfig, Complex.real_smul, Complex.ofReal_neg]
    linear_combination (‖k‖ : ℂ) * (((bracket k ^ 2)⁻¹ : ℝ) : ℂ) *
      configuration a k i * Complex.I_mul_I
  have hvX : X 2 v := by
    have hWeighted : xWeight 2 v =ᵐ[volume] xWeight 2 (vectorField g + trialEnergyConfiguration b) :=
      hSum.mono fun k hk => congrArg (fun z : Component → ℂ => bracket k ^ 2 • z) hk
    refine ⟨fun i => (hSumX.1 i).ae_eq (hWeighted.symm.mono fun k hk => congrFun hk i), ?_⟩
    filter_upwards [hInput.2] with k hk
    have hV : v k = (-Complex.I * (‖k‖ : ℂ)) • (g - Complex.I • trialEnergyConfiguration a) k := by
      rfl
    change Screen k (bracket k ^ 2 • v k)
    rw [hV, smul_comm]
    exact screen_smul _ hk
  refine ⟨hvX, (Canonical.SmallBranch.coordinates_congr hvX hSumX hSum).trans ?_⟩
  rw [coordinates_add hv hOutput, trialEnergyConfiguration_coordinates]

end QG.Scalar.Laboratory
