import QG.Scalar.Fields.Flight.Screen.FlightFramePair
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Geometry.DifferenceProof (mapValid)
open private annulus_indicator_contracts from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private frame_pair_phase from QG.Scalar.Fields.Flight.Screen.FlightFramePair
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_truncate (c : Constants)
    {b R P : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hP : 1 ≤ P) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ} {T : Tangent} {z : Amp}, 1 ≤ l →
      StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
      Amplitude z → normAmp z ≤ P →
      let w := fun k : Space3 => (1+b*‖k‖)^8
      Amplitude (weightedAmp z w) → normAmp (weightedAmp z w) ≤ P*l^16 →
      normAmp (weightedAmp z (fun k => (w k)⁻¹)) ≤ P*(l⁻¹)^16 →
      normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ P*(l⁻¹)^2 →
      ∀ {a : ℂ}, ‖a‖ = 1 →
      let u := T.inverse (a • z)
      let f := flightFrameSeed c T l (a • z)
      AmpCore c f ∧ Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ C ∧
        Amplitude (toEnergy c u) ∧ normAmp (f - toEnergy c u) ≤ C*(l⁻¹)^14 ∧
        normAmp (toAmp c f - u) ≤ C*(l⁻¹)^16 ∧
        normAmp (weightedAmp (a • z) (fun k => (1+b*‖k‖)⁻¹)) ≤ P*(l⁻¹)^2 ∧
        xNorm 1 f ≤ C*l^3 := by

  obtain ⟨D, hD, hCrop⟩ := flight_frame_crop c hb
  obtain ⟨D₀, _, hOrders⟩ := flight_frame_orders c hb
  let Q := R * P
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hR hP
  let C := max (D*Q) (D₀*Q)
  have hDC : D*Q ≤ C := le_max_left ..
  refine ⟨C, (one_le_mul_of_one_le_of_one_le hD hQ).trans hDC, ?_⟩
  intro l T z hl hT hI hz hzNorm w hw hwNorm hmNorm hLowNorm a ha u f
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hBase (k : Space3) : 1 ≤ 1 + b * ‖k‖ :=
    le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg k))
  have hReciprocal {s : Space3 → ℝ} (hs : Measurable s) (hs₁ : ∀ k, 1 ≤ s k) :
      Amplitude (weightedAmp z (fun k => (s k)⁻¹)) := by
    apply weighted_amp_of_bound hz hs.inv zero_le_one
    intro k
    change |(s k)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hs₁ k)))]
    exact inv_le_one_of_one_le₀ (hs₁ k)
  have hwNeg := hReciprocal (s := w) (by dsimp [w]; fun_prop)
    (fun k => one_le_pow₀ (hBase k))
  have hLow := hReciprocal (s := fun k => 1 + b*‖k‖) (by fun_prop) hBase
  obtain ⟨hWa, hWaNorm, haNorm⟩ := frame_pair_phase hz ha w hw
  have hmPhase := (frame_pair_phase hz ha _ hwNeg).2.1.trans_le hmNorm
  have hLowPhase := (frame_pair_phase hz ha _ hLow).2.1.trans_le hLowNorm
  have hzPhase := amplitude_smul a hz
  have hu : Amplitude u := mapValid T.continuous.2 hzPhase
  have huNorm : normAmp u ≤ Q :=
    (hI.direct hzPhase).trans (mul_le_mul_of_nonneg_left (haNorm.trans_le hzNorm) hR₀)
  obtain ⟨hPlus, hPlusNorm⟩ := hT.inverse 8 (by decide) le_rfl hzPhase hWa
  obtain ⟨hMinus, hMinusNorm⟩ :=
    flight_frame_negative hb.le hR₀ hI (j := 8) (by decide) le_rfl hzPhase
  have hp : normAmp (weightedAmp u w) ≤ Q*l^16 :=
    (hPlusNorm.trans (mul_le_mul_of_nonneg_left (hWaNorm.trans_le hwNorm) hR₀)).trans_eq
      (mul_assoc R P _).symm
  have hm : normAmp (weightedAmp u (fun k => (w k)⁻¹)) ≤ Q*(l⁻¹)^16 :=
    (hMinusNorm.trans (mul_le_mul_of_nonneg_left hmPhase hR₀)).trans_eq (mul_assoc R P _).symm
  obtain ⟨hCore, _, _, hDouble, hDoubleNorm, hAmpErr, hEnergyErr⟩ :=
    hCrop hl hQ hu huNorm hPlus hp hMinus hm
  obtain ⟨hX,_,hX'⟩ := hOrders hl hQ hu huNorm hPlus hp
  have hEnergy : Amplitude (toEnergy c u) := by
    have hZero : xWeight 0 (toEnergy c u) = toEnergy c u := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hZero] using (lower_X (n := 0) (by decide) hX).1
  have hl₀ := zero_le_one.trans hl
  refine ⟨hCore,hDouble,hDoubleNorm.trans hDC,hEnergy,
    hEnergyErr.trans (mul_le_mul_of_nonneg_right hDC (by positivity)),
    hAmpErr.trans (mul_le_mul_of_nonneg_right hDC (by positivity)),hLowPhase,?_⟩
  let V := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hV : MeasurableSet V :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have he : xWeight 1 f = V.indicator (xWeight 1 (toEnergy c u)) := by
    change xWeight 1 (toEnergy c (V.indicator u)) = _
    funext k
    by_cases hk : k ∈ V <;> simp [xWeight,toEnergy,weightedAmp,hk]
  unfold xNorm
  rw [he]
  exact (annulus_indicator_contracts hV hX).trans (hX'.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))

end QG.Scalar.Fields
