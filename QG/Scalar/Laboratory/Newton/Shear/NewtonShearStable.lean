import QG.Scalar.Laboratory.Newton.Shear.NewtonShearRiesz
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! Uniform stability of the masked shear near a fixed energy amplitude. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (xWeight_sub)
open private trialEnergyConfiguration_weight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Add the cutoff quadratic configuration to the energy input. -/
def newtonMaskedCentre (c : Constants) (cut : ShearCut) (L : ℝ) (y : Amp) : Amp :=
  let u := trialStrongWhiteInput (coordinates 2 y)
  y + trialEnergyConfiguration (newtonShearRiesz c cut L u u)

private theorem shear_configuration_distance (u v : realFrameSpace) :
    xNorm 2 (trialEnergyConfiguration u - trialEnergyConfiguration v) = ‖u - v‖ := by
  have h := config_isometry.dist_eq u v
  rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub (config_valid u) (config_valid v),
    ampLp_norm (amplitude_sub (config_valid u) (config_valid v))] at h
  simpa only [xNorm, xWeight_sub, trialEnergyConfiguration_weight] using h

private theorem shear_diagonal_sub (B : ↥realFrameSpace →L[ℝ] ↥realFrameSpace →L[ℝ] ↥realFrameSpace)
    (u v : realFrameSpace) : B v v - B u u = B (v - u) v + B u (v - u) := by
  have hLeft : B (v - u) v = B v v - B u v :=
    congrArg (fun A : ↥realFrameSpace →L[ℝ] ↥realFrameSpace => A v) (map_sub B v u)
  have hRight : B u (v - u) = B u v - B u u := map_sub (B u) v u
  rw [hLeft, hRight]
  abel

/-- At sufficiently large scales, one order-two neighbourhood of the reference
input gives a prescribed order-two error from its uncut centre. -/
theorem newton_shear_stable (c : Constants) (cut : ShearCut) {x : Amp} (hx : X 2 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, X 2 y → xNorm 2 (y - x) ≤ δ →
      xNorm 2 (newtonMaskedCentre c cut L y - newtonStrongCentre c x) ≤ ε := by
  let u := trialStrongWhiteInput (coordinates 2 x)
  obtain ⟨C, hC, hBound⟩ := newton_shear_riesz_bound c
  let K := 1 + 2 * C * (2 * ‖u‖ + 2)
  have hK : 0 < K := by dsimp only [K]; positivity
  let δ := min 1 ((ε / 2) / K)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (half_pos hε) hK)
  have hδOne : δ ≤ 1 := min_le_left _ _
  have hδPrice : K * δ ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (newton_shear_riesz_limit c cut u u)
    (ε / 2) (half_pos hε)] with L hTail y hy hyNear
  rw [dist_eq_norm] at hTail
  let v := trialStrongWhiteInput (coordinates 2 y)
  let B := newtonShearRiesz c cut L
  let a := B v v
  let b := trialEinsteinStrongRiesz c u u
  let D := xNorm 2 (y - x)
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  have hD : D ≤ δ := hyNear
  have hyx := trialShearCoordinates_sub hy hx
  have hInput : ‖v - u‖ ≤ 2 * D := by
    change ‖trialStrongWhiteInput (coordinates 2 y) - trialStrongWhiteInput (coordinates 2 x)‖ ≤ _
    rw [← map_sub, ← hyx.2, trialStrongWhiteInput_coordinates hyx.1]
    exact shift_bound hyx.1
  have hV : ‖v‖ ≤ ‖u‖ + 2 := by
    calc
      ‖v‖ = ‖(v - u) + u‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hInput, hD.trans hδOne]
  have hQuad : ‖B v v - B u u‖ ≤ C * (2 * D) * (2 * ‖u‖ + 2) := by
    rw [shear_diagonal_sub B u v]
    calc
      _ ≤ ‖B (v - u) v‖ + ‖B u (v - u)‖ := norm_add_le _ _
      _ ≤ C * ‖v - u‖ * ‖v‖ + C * ‖u‖ * ‖v - u‖ :=
        add_le_add (hBound cut L (v - u) v) (hBound cut L u (v - u))
      _ = C * ‖v - u‖ * (‖v‖ + ‖u‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hInput hC.le)
        (by linarith only [hV]) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hC.le (mul_nonneg (by norm_num) hD₀))
  have hOut : ‖a - b‖ ≤ C * (2 * D) * (2 * ‖u‖ + 2) + ε / 2 := by
    calc
      _ = ‖(B v v - B u u) + (B u u - b)‖ := by congr 1; dsimp only [a]; abel
      _ ≤ ‖B v v - B u u‖ + ‖B u u - b‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hQuad hTail.le
  have hCentre : newtonMaskedCentre c cut L y - newtonStrongCentre c x =
      (y - x) + (trialEnergyConfiguration a - trialEnergyConfiguration b) := by
    change (y + trialEnergyConfiguration a) - (x + trialEnergyConfiguration b) = _
    abel
  have hConfig := (trialShearCoordinates_sub (trialEnergyConfiguration_X a)
    (trialEnergyConfiguration_X b)).1
  rw [hCentre]
  calc
    _ ≤ D + xNorm 2 (trialEnergyConfiguration a - trialEnergyConfiguration b) :=
      xNorm_add_le hyx.1 hConfig
    _ = D + ‖a - b‖ := by rw [shear_configuration_distance]
    _ ≤ D + (C * (2 * D) * (2 * ‖u‖ + 2) + ε / 2) := add_le_add (le_refl D) hOut
    _ = K * D + ε / 2 := by dsimp only [K]; ring
    _ ≤ ε := by
      have hPrice := (mul_le_mul_of_nonneg_left hD hK.le).trans hδPrice
      linarith only [hPrice]

end QG.Scalar.Laboratory
