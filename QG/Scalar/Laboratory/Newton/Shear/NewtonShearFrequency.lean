import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

/-! The free frequency in the white coordinates of the physical shear. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open private trialRotate_X trialStrongWhiteInput_pairWeight
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

set_option autoImplicit false

/-- The free vector field contributes the negative radial multiplier after
rotation by `Complex.I` in the white coordinates, also with the pairing weight. -/
theorem newton_shear_frequency {g : Amp} (hg : X 2 g) (hv : X 2 (vectorField g)) :
    let U := fun y => trialStrongWhiteInput (coordinates 2 y)
    let T := fun y => weightedAmp y trialShearPairWeight
    (frameRep (U (vectorField g)) =ᵐ[volume]
      weightedAmp (frameRep (U (Complex.I • g))) (fun k => -‖k‖)) ∧
    (frameRep (U (T (vectorField g))) =ᵐ[volume]
      weightedAmp (frameRep (U (T (Complex.I • g)))) (fun k => -‖k‖)) := by
  intro U T
  have hi := trialRotate_X hg
  have hFrequency : frameRep (U (vectorField g)) =ᵐ[volume]
      weightedAmp (frameRep (U (Complex.I • g))) (fun k => -‖k‖) := by
    dsimp only [U]
    rw [trialStrongWhiteInput_coordinates hv, trialStrongWhiteInput_coordinates hi]
    filter_upwards [shift_rep hv, shift_rep hi] with k hkv hki
    rw [hkv]
    change shiftAmp (xWeight 2 (vectorField g)) k = (-‖k‖) • frameRep
      (shift (xWeight 2 (Complex.I • g))) k
    rw [hki]
    have hEven : bracket (-k) = bracket k := by simp [bracket]
    funext a
    by_cases ha : a = sc <;>
      simp only [shiftAmp, rotateScalar, signAmp, undoScalar, realMate, xWeight, weightedAmp,
        vectorField, ha, ite_true, ite_false, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
        smul_eq_mul, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_neg, hEven, norm_neg] <;> ring
  refine ⟨hFrequency, ?_⟩
  have hWeightedV : frameRep (U (T (vectorField g))) =ᵐ[volume]
      weightedAmp (frameRep (U (vectorField g))) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight hv
  have hWeightedI : frameRep (U (T (Complex.I • g))) =ᵐ[volume]
      weightedAmp (frameRep (U (Complex.I • g))) trialShearPairWeight :=
    trialStrongWhiteInput_pairWeight hi
  filter_upwards [hFrequency, hWeightedV, hWeightedI] with k hk hkv hki
  rw [hkv]
  simp only [weightedAmp] at hk hki ⊢
  rw [hk, hki, smul_comm]

end QG.Scalar.Laboratory
