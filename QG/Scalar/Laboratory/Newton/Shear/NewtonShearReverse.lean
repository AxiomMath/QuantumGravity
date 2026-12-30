import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearStable

/-! The reversed quadratic shear and its stability under the physical cutoff. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_smul x_add x_smul xNorm_smul)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private trialEnergyConfiguration_weight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem shear_reverse_neg_X {z : Amp} (hz : X 2 z) : X 2 (-z) := by
  simpa only [neg_one_smul] using x_smul (-1 : ℝ) hz

private theorem shear_reverse_norm_neg {z : Amp} (hz : X 2 z) : xNorm 2 (-z) = xNorm 2 z := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using xNorm_smul (-1 : ℝ) hz

/-- Reversing the sign before and after the forward shear inverts it on X₂. -/
theorem newton_strong_centre_reverse (c : Constants) {y : Amp} (hy : X 2 y) :
    newtonStrongCentre c (-(newtonStrongCentre c y)) = -y := by
  let B := trialEinsteinStrongRiesz c
  let u := trialStrongWhiteInput (coordinates 2 y)
  let w := B u u
  let z := newtonStrongCentre c y
  have hz : X 2 z := (newton_strong_centre_coordinates c hy).1
  have hWeight : xWeight 2 z = xWeight 2 y + configuration w := by
    change xWeight 2 (y + trialEnergyConfiguration w) = _
    rw [← trialEnergyConfiguration_weight w]
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]
  have hInput : trialStrongWhiteInput (coordinates 2 z) = u := by
    rw [trialStrongWhiteInput_coordinates hz, hWeight, shift_add hy (config_valid w),
      shift_config, add_zero]
    exact (trialStrongWhiteInput_coordinates hy).symm
  have hCoords : coordinates 2 (-z) = -coordinates 2 z := by
    simpa only [neg_one_smul] using coordinates_smul (-1 : ℝ) hz
  have hNegInput : trialStrongWhiteInput (coordinates 2 (-z)) = -u := by
    rw [hCoords, map_neg, hInput]
  have hDiagonal : B (-u) (-u) = B u u := by
    calc
      B (-u) (-u) = -(B u (-u)) :=
        congrArg (fun A : ↥realFrameSpace →L[ℝ] ↥realFrameSpace => A (-u)) (map_neg B u)
      _ = B u u := by rw [map_neg (B u) u, neg_neg]
  change -z + trialEnergyConfiguration
    (B (trialStrongWhiteInput (coordinates 2 (-z))) (trialStrongWhiteInput (coordinates 2 (-z)))) = -y
  rw [hNegInput, hDiagonal]
  change -(y + trialEnergyConfiguration w) + trialEnergyConfiguration w = -y
  abel

/-- At sufficiently large scales the sign-reversed masked shear brings a whole
order-two neighbourhood of the uncut forward centre back near its input. -/
theorem newton_shear_reverse (c : Constants) (cut : ShearCut) {y : Amp} (hy : X 2 y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {x : Amp}, X 2 x →
      xNorm 2 (x - newtonStrongCentre c y) ≤ δ → xNorm 2 (-newtonMaskedCentre c cut L (-x) - y) ≤ ε := by
  let z := newtonStrongCentre c y
  have hz : X 2 z := (newton_strong_centre_coordinates c hy).1
  obtain ⟨δ, hδ, hStable⟩ := newton_shear_stable c cut (x := -z) (shear_reverse_neg_X hz) hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hStable] with L hL x hx hNear
  have hClose : xNorm 2 (-x - -z) ≤ δ := by
    rw [show -x - -z = -(x - z) by abel, shear_reverse_norm_neg (trialShearCoordinates_sub hx hz).1]
    exact hNear
  let a := newtonMaskedCentre c cut L (-x)
  have hResult : xNorm 2 (a - newtonStrongCentre c (-z)) ≤ ε :=
    hL (shear_reverse_neg_X hx) hClose
  have hReverse : newtonStrongCentre c (-z) = -y := newton_strong_centre_reverse c hy
  rw [hReverse] at hResult
  have ha : X 2 a := by
    unfold a newtonMaskedCentre
    exact x_add (shear_reverse_neg_X hx) (trialEnergyConfiguration_X _)
  change xNorm 2 (-a - y) ≤ ε
  rw [show -a - y = -(a - -y) by abel,
    shear_reverse_norm_neg (trialShearCoordinates_sub ha (shear_reverse_neg_X hy)).1]
  exact hResult

end QG.Scalar.Laboratory
