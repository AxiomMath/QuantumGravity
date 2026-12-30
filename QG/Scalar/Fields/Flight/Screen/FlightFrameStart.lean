import QG.Scalar.Fields.Flight.Screen.FlightFrameInitial
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

noncomputable section

open Filter MeasureTheory Set
open scoped SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private frame_pair_phase from QG.Scalar.Fields.Flight.Screen.FlightFramePair
open private annulus_indicator_contracts from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option maxHeartbeats 1000000 in
theorem flight_frame_start (c : Constants) {b R P : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hP : 1 ≤ P) (r : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l →
    ∀ {T : Tangent}, StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
    ∀ {z g : Amp}, SmoothEnergy z → Amplitude g →
    ∀ f : Component → 𝓢(Space3, ℂ),
    (∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)) →
    (∀ a, (∫ k, ((1+‖k‖/l^2)^1 * ‖z k a - faceFlatComplexFourier (f a) k‖)^2) ≤
      (P*(l⁻¹)^(r+2))^2) →
    ∀ {a : ℂ}, ‖a‖ = 1 →
      normAmp (flightFrameSeed c T l (a • g) - flightFrameSeed c T l (a • z)) ≤ K*(l⁻¹)^r := by

  obtain ⟨C, _, hRamp⟩ := flight_frame_ramp c hb hR
  let U := Real.sqrt (Fintype.card Component)
  let K := max 1 (C * (U * P))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro l hl T hT hI z g hz hg f he hErr a ha
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hz₀ := X_zero_iff.mp (hz 0)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hEP : 0 ≤ P * (l⁻¹)^(r+2) := mul_nonneg (zero_le_one.trans hP) (by positivity)
  obtain ⟨hW, hW'⟩ := flight_frame_raw f hg hz he hl hEP hErr
  obtain ⟨hWa, hWa', _⟩ := frame_pair_phase (amplitude_sub hg hz₀) ha _ hW
  rw [smul_sub] at hWa hWa'
  obtain ⟨_, hEnergy, hBound⟩ := hRamp hT hI hl (mul_nonneg hU hEP)
    (amplitude_smul a hg) (amplitude_smul a hz₀) hWa (hWa'.trans_le hW')
  let u := toEnergy c (T.inverse (a • g))
  let v := toEnergy c (T.inverse (a • z))
  let S := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hCut : flightFrameSeed c T l (a • g) - flightFrameSeed c T l (a • z) =
      S.indicator (u-v) := by
    funext k j
    change
      toEnergy c (S.indicator (T.inverse (a • g))) k j -
          toEnergy c (S.indicator (T.inverse (a • z))) k j =
        S.indicator (u-v) k j
    by_cases hk : k ∈ S <;> simp [toEnergy, weightedAmp, u, v, Pi.sub_apply, hk]
  have hPow : l^2 * (l⁻¹)^(r+2) = (l⁻¹)^r := by
    rw [Nat.add_comm r 2, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hl₀.ne',
      one_pow, one_mul]
  rw [hCut]
  calc
    _ ≤ normAmp (u-v) := annulus_indicator_contracts hS hEnergy
    _ ≤ C * (l^2 * (U * (P * (l⁻¹)^(r+2)))) := hBound
    _ = C * (U * P) * (l^2 * (l⁻¹)^(r+2)) := by ring
    _ ≤ K * (l⁻¹)^r := by
      rw [hPow]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QG.Scalar.Fields
