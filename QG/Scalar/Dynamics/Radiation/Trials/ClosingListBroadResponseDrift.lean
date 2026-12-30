import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPhysical
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighWait

/-! The two endpoint drifts approach the corresponding uncut quadratic shears. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open QG.Scalar.Laboratory
  (newtonMaskedCentre newtonStrongCentre newton_shear_physical newton_shear_stable newton_strong_centre)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_eq_of_ae xNorm_zero)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub x_sub)
open private flightTwo flightTwo_coordinates from QG.Scalar.Fields.Peierls.WaitSecondVariation
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall

set_option autoImplicit false

private theorem response_drift_toEnergy_sub (c : Constants) (f g : Amp) :
    toEnergy c (f - g) = toEnergy c f - toEnergy c g := by
  funext k
  exact smul_sub _ _ _

private theorem response_weighted_drift {c : Constants} (A : Shear c) {u : Amp}
    (hu : Amplitude u) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) u)) :
    let p := coordinates 2 (toEnergy c u)
    (∀ l, X 2 (toEnergy c (broadFreeDrift A l u))) ∧
      Tendsto (fun l => coordinates 2 (toEnergy c (broadFreeDrift A l u))) atTop
        (𝓝 (trialEinsteinStrongShear c p p)) := by
  intro p
  let x := toEnergy c u
  let centre (l : ℝ) :=
    toEnergy c (responseLargeKickCenterLabel A (zero_lt_one.trans_le (le_max_left 1 l)) u)
  have hPhysical (l : ℝ) :
      X 2 x ∧ X 2 (centre l) ∧ centre l =ᵐ[volume] newtonMaskedCentre c A.cut (max 1 l) x :=
    newton_shear_physical A (zero_lt_one.trans_le (le_max_left 1 l)) hu hw
  have hx : X 2 x := (hPhysical 1).1
  obtain ⟨_, _, hStrong⟩ := newton_strong_centre c
  obtain ⟨hStrongX, hStrongCoordinates, _⟩ := hStrong hx
  have hCentre : Tendsto (fun l => coordinates 2 (centre l)) atTop
      (𝓝 (coordinates 2 (newtonStrongCentre c x))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hStable⟩ := newton_shear_stable c A.cut hx (half_pos hε)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hStable] with l hl hAt
    obtain ⟨_, hlX, hMask⟩ := hPhysical l
    rw [dist_eq_norm, ← coordinates_sub hlX hStrongX]
    refine (coordinates_norm_le_xNorm (x_sub hlX hStrongX)).trans_lt ?_
    rw [xNorm_eq_of_ae 2 (hMask.sub EventuallyEq.rfl), max_eq_right hl]
    exact (hAt hx (by simpa only [sub_self, xNorm_zero] using hδ.le)).trans_lt (half_lt_self hε)
  have hDrift (l : ℝ) : toEnergy c (broadFreeDrift A l u) = centre l - x :=
    response_drift_toEnergy_sub c _ _
  refine ⟨fun l => ?_, ?_⟩
  · rw [hDrift]
    exact x_sub (hPhysical l).2.1 hx
  · have hLimit := hCentre.sub (tendsto_const_nhds (x := coordinates 2 x))
    rw [hStrongCoordinates, add_sub_cancel_left] at hLimit
    refine hLimit.congr fun l => ?_
    rw [hDrift, coordinates_sub (hPhysical l).2.1 hx]

theorem broad_response_drift {c : Constants} {u : Amp} (hu : Amplitude u)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) u)) (T : ℝ) :
    let p (s : ℝ) := coordinates 2 (freeFlight s (toEnergy c u))
    let B := trialEinsteinStrongShear c
    Tendsto (fun l => responseDriftPart c l u T) atTop
      (𝓝 (flightTwo T (B (p 0) (p 0)) - flightTwo 0 (B (p T) (p T)))) := by
  intro p B
  have hwFlight (m : ℕ) : Amplitude (weightAmp (labelWeight m) (freeFlight T u)) := by
    rw [softBall_weight_flight]
    exact freeFlight_valid T (hw m)
  obtain ⟨hInX, hIn⟩ := response_weighted_drift (lateShear c) hu hw
  obtain ⟨hOutX, hOut⟩ := response_weighted_drift (lateShear c) (freeFlight_valid T hu) hwFlight
  have hLeft : Tendsto
      (fun l => flightTwo T (coordinates 2 (toEnergy c (broadFreeDrift (lateShear c) l u))))
      atTop (𝓝 (flightTwo T (B (p 0) (p 0)))) := by
    simpa only [Function.comp_def, B, p, freeFlight_zero] using
      ((flightTwo T).continuous.tendsto _).comp hIn
  have hRight : Tendsto
      (fun l => flightTwo 0 (coordinates 2
        (toEnergy c (broadFreeDrift (lateShear c) l (freeFlight T u)))))
      atTop (𝓝 (flightTwo 0 (B (p T) (p T)))) := by
    simpa only [Function.comp_def, B, p, toEnergy_flight] using
      ((flightTwo 0).continuous.tendsto _).comp hOut
  refine (hLeft.sub hRight).congr fun l => ?_
  have hIn₀ := (lower_X (n := 0) (by decide) (hInX l)).1
  have hOut₀ := (lower_X (n := 0) (by decide) (hOutX l)).1
  simp only [responseDriftPart, response_drift_toEnergy_sub, toEnergy_flight,
    coordinates_sub (freeFlight_X T hIn₀) hOut₀, flightTwo_coordinates T (hInX l),
    phaseFreeFlight_coordinates T hIn₀, flightTwo_coordinates 0 (hOutX l), phaseFreeFlight_zero]

end QG.Scalar.Dynamics.Radiation
