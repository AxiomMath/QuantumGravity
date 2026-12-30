import QG.Scalar.Integration.LocalTests.RegisteredNearbyField
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProduct

/-! Nearby-position compression on the labelled active annular pattern. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped FourierTransform

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay

open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private delayFourierCoord from QG.Scalar.Scattering.Delay.FieldDelayMeshClose
open private fieldPositionMultiplier fieldPositionMultiplier_ae
  from QG.Scalar.Scattering.Delay.FieldPositionClose
open private fourier_coordinate_ae from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates

set_option autoImplicit false

private theorem nearbyIndicator_bounds {n : ℕ} (A : Set (Position n)) (z : Position n) :
    A.indicator (fun _ => (1 : ℝ)) z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ A <;> simp [hz]

private def nearbyIndicator {n : ℕ} {A : Set (Position n)} (hA : MeasurableSet A) :
    Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)) :=
  fieldPositionMultiplier (A.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hA)
    (nearbyIndicator_bounds A)

/-- The binomially normalized position-space port of one labelled pattern. -/
def nearbyPort {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (p q : ℕ) (s : Spins (p + q)) : x.H.E →L[ℂ] Lp ℂ 2 (volume : Measure (Position (p + q))) :=
  let F := Lp.fourierTransformₗᵢ (Position (p + q)) ℂ
  let hA := (trialActivePattern_measurable hV (trialAnnularPattern p q)).preimage
    (toShell_preserving (p + q)).measurable
  F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Real.sqrt ((p + q).choose p : ℝ) : ℂ) • (nearbyIndicator hA).comp (delayFourierCoord x s))

/-- Fourier readback in the original shell coordinates. -/
theorem nearbyPort_ae {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (p q : ℕ) (s : Spins (p + q)) (v : x.H.E) :
    (𝓕 (nearbyPort x hV p q s v) : Lp ℂ 2 (volume : Measure (Position (p + q))))
      =ᵐ[volume] fun z =>
      (Real.sqrt ((p + q).choose p : ℝ) : ℂ) *
        (trialActivePattern V (trialAnnularPattern p q)).indicator
          (fun k => x.F.wave (p + q) v k s) (toShell z) := by
  let F := Lp.fourierTransformₗᵢ (Position (p + q)) ℂ
  let A := trialActivePattern V (trialAnnularPattern p q)
  let B := toShell ⁻¹' A
  let hB : MeasurableSet B := (trialActivePattern_measurable hV (trialAnnularPattern p q)).preimage
    (toShell_preserving (p + q)).measurable
  let a := (Real.sqrt ((p + q).choose p : ℝ) : ℂ)
  let u := delayFourierCoord x s v
  change ⇑(F (F.symm (a • nearbyIndicator hB u))) =ᵐ[volume] _
  rw [F.apply_symm_apply]
  filter_upwards [Lp.coeFn_smul a (nearbyIndicator hB u),
    fieldPositionMultiplier_ae (measurable_const.indicator hB) (nearbyIndicator_bounds B) u,
    fourier_coordinate_ae x s v] with z hScale hMask hWave
  change u z = _ at hWave
  change nearbyIndicator hB u z = _ at hMask
  rw [hScale, Pi.smul_apply, smul_eq_mul, hMask, hWave]
  by_cases hz : toShell z ∈ A
  · rw [Set.indicator_of_mem (show z ∈ B from hz), Set.indicator_of_mem hz, Complex.ofReal_one, one_mul]
  · rw [Set.indicator_of_notMem (show z ∉ B from hz), Set.indicator_of_notMem hz,
      Complex.ofReal_zero, zero_mul]

/-- Compress the nearby-position multiplier on the active slots and sum over spins. -/
def nearbyPattern {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (g : Bump) (D : ℝ) (p q : ℕ) : Op x.H :=
  ∑ s : Spins (p + q), (nearbyPort x hV p q s).adjoint.comp
    ((nearbyMultiplier c g D (trialAnnularPattern p q)).comp (nearbyPort x hV p q s))

/-- The labelled pattern compression acts on the split field families at either time end. -/
theorem nearbyPattern_field {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    (g : Bump) (D : ℝ) (p q : ℕ) (out : Bool) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (nearbyPattern x hV g D p q) := by
  apply nearbyCompression_field x g D (trialAnnularPattern p q) out (nearbyPort x hV p q)
    (fun z => (trialActivePattern V (trialAnnularPattern p q)).indicator
      (fun _ => (Real.sqrt ((p + q).choose p : ℝ) : ℂ)) (toShell z))
  intro s v
  refine (nearbyPort_ae x hV p q s v).mono fun z hz => hz.trans ?_
  by_cases hz' : toShell z ∈ trialActivePattern V (trialAnnularPattern p q)
  · simp only [Set.indicator_of_mem hz']
  · simp only [Set.indicator_of_notMem hz', mul_zero, zero_mul]


end QG.Scalar.Integration.RegisteredNearby
