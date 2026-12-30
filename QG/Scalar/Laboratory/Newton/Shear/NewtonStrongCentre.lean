import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! The forward quadratic shear in the physical energy amplitudes. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_add x_add)
open QG.Scalar.Geometry.Dirichlet (ampLp_tendsto_of_coordinates)
open private trialEnergyConfiguration_weight from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Add the quadratic conjugate configuration to the energy input. -/
def newtonStrongCentre (c : Constants) (y : Amp) : Amp :=
  let u := trialStrongWhiteInput (coordinates 2 y)
  y + trialEnergyConfiguration (trialEinsteinStrongRiesz c u u)

private theorem newton_strong_centre_coordinates (c : Constants) {y : Amp} (hy : X 2 y) :
    X 2 (newtonStrongCentre c y) ∧
      coordinates 2 (newtonStrongCentre c y) =
        coordinates 2 y + trialEinsteinStrongShear c (coordinates 2 y) (coordinates 2 y) := by
  let u := trialStrongWhiteInput (coordinates 2 y)
  let w := trialEinsteinStrongRiesz c u u
  have hw := trialEnergyConfiguration_X w
  change X 2 (y + trialEnergyConfiguration w) ∧ _
  refine ⟨x_add hy hw, ?_⟩
  change coordinates 2 (y + trialEnergyConfiguration w) = _
  rw [coordinates_add hy hw, trialEnergyConfiguration_coordinates]
  rfl

/-- The forward shear preserves the order-two energy domain and changes
its physical amplitude by at most a quadratic error. -/
theorem newton_strong_centre (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ {y : Amp}, X 2 y →
      X 2 (newtonStrongCentre c y) ∧
        coordinates 2 (newtonStrongCentre c y) =
          coordinates 2 y + trialEinsteinStrongShear c (coordinates 2 y) (coordinates 2 y) ∧
        xNorm 2 (newtonStrongCentre c y - y) ≤ C * xNorm 2 y ^ 2 := by
  let B := trialEinsteinStrongRiesz c
  obtain ⟨M, hM, hBound⟩ := B.isBoundedBilinearMap.bound
  refine ⟨4 * M, by positivity, ?_⟩
  intro y hy
  obtain ⟨hX, hCoordinates⟩ := newton_strong_centre_coordinates c hy
  refine ⟨hX, hCoordinates, ?_⟩
  let u := trialStrongWhiteInput (coordinates 2 y)
  let w := B u u
  have hInput : ‖u‖ ≤ 2 * xNorm 2 y := by
    rw [show u = shift (xWeight 2 y) from trialStrongWhiteInput_coordinates hy]
    exact shift_bound hy
  calc
    xNorm 2 (newtonStrongCentre c y - y) = ‖w‖ := by
      change xNorm 2 (y + trialEnergyConfiguration w - y) = _
      rw [add_sub_cancel_left, xNorm, trialEnergyConfiguration_weight, normAmp, config_pair,
        Complex.ofReal_re, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ M * ‖u‖ * ‖u‖ := hBound u u
    _ = M * ‖u‖ ^ 2 := by ring
    _ ≤ M * (2 * xNorm 2 y) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInput 2) hM.le
    _ = (4 * M) * xNorm 2 y ^ 2 := by ring

/-- The forward correction leaves the weighted commuting input unchanged,
so the literal inverse removes the same correction. -/
theorem newton_strong_centre_inverse (c : Constants) {y : Amp} (hy : X 2 y) :
    trialEinsteinInverse c (newtonStrongCentre c y) = y := by
  let u := trialStrongWhiteInput (coordinates 2 y)
  let w := trialEinsteinStrongRiesz c u u
  have hWeight : xWeight 2 (newtonStrongCentre c y) = xWeight 2 y + configuration w := by
    change xWeight 2 (y + trialEnergyConfiguration w) = _
    rw [← trialEnergyConfiguration_weight w]
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, smul_add]
  have hInput : trialStrongWhiteInput (coordinates 2 (newtonStrongCentre c y)) = u := by
    rw [trialStrongWhiteInput_coordinates (newton_strong_centre_coordinates c hy).1,
      hWeight, shift_add hy (config_valid w), shift_config, add_zero]
    exact (trialStrongWhiteInput_coordinates hy).symm
  rw [trialEinsteinInverse, hInput]
  change y + trialEnergyConfiguration w - trialEnergyConfiguration w = y
  exact add_sub_cancel_right y _

/-- A compact set of times with continuous order-two input coordinates
has a compact family of fitted centres in the amplitude Hilbert space. -/
theorem newton_strong_centre_compact {A : Set ℝ} (c : Constants) (hA : IsCompact A)
    {u : ℝ → Amp} (hu : ∀ t ∈ A, X 2 (u t))
    (h : ContinuousOn (fun t => coordinates 2 (u t)) A) :
    IsCompact (ampLp '' ((fun t => newtonStrongCentre c (u t)) '' A)) := by
  have hCentre (t : ℝ) (ht : t ∈ A) := newton_strong_centre_coordinates c (hu t ht)
  have hShear := ((trialEinsteinStrongShear c).continuous.comp_continuousOn h).clm_apply h
  have hPhase : ContinuousOn (fun t => coordinates 2 (newtonStrongCentre c (u t))) A :=
    (h.add hShear).congr fun t ht => (hCentre t ht).2
  have hPhaseA := continuousOn_iff_continuous_domRestrict.mp hPhase
  have hLp : ContinuousOn (fun t => ampLp (newtonStrongCentre c (u t))) A := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro t
    exact ampLp_tendsto_of_coordinates (hCentre t t.property).1
      (fun r : A => (hCentre r r.property).1) hPhaseA.continuousAt
  simpa only [Set.image_image, Function.comp_def] using hA.image_of_continuousOn hLp

end QG.Scalar.Laboratory
