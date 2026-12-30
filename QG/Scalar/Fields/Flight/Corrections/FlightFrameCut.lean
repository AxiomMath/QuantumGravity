import QG.Scalar.Fields.Flight.Corrections.FlightFrameCrop
import QG.Scalar.Fields.Flight.Corrections.FlightFrameOrders
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNegative
import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

/-! Normalize the compact launch in the predicted frame, using an annular
core representative in the signed physical evolution. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)
open private annulus_indicator_valid annulus_indicator_contracts from
  QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private norm_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1700000

/-- The exact launch used in the energy equation. The same band is used
on both quadratures of the normalized complex tensor. -/
def flightFrameSeed (c : Constants) (T : Tangent) (l : ℝ) (z : Amp) : Amp :=
  toEnergy c ({k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (T.inverse z))

/-- The amplitude cap is the unweighted frame bound, independent of
the symbol and moment estimates used in the other bounds. -/
def FlightFrameLaunch (c : Constants) (T : Tangent) (l R D : ℝ) (z : Amp) : Prop :=
  let f := flightFrameSeed c T l z
  AmpCore c f ∧ normAmp (toAmp c f) ≤ R ∧
  Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ D ∧
  normAmp f ≤ D*l ∧ xNorm 1 f ≤ D*l^3 ∧
  normAmp (toAmp c f - T.inverse z) ≤ D*(l⁻¹)^16 ∧
  X 1 (toEnergy c (T.inverse z)) ∧
  normAmp (f - toEnergy c (T.inverse z)) ≤ D*(l⁻¹)^14

theorem flight_frame_cut (c : Constants) {b R P : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hP : 1 ≤ P) :
    ∃ D ≥ (1:ℝ), ∀ {l : ℝ} {T : Tangent} {z : Amp}, 1 ≤ l →
      StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
      Amplitude z → normAmp z = 1 →
      let w := fun k : Space3 => (1+b*‖k‖)^8
      Amplitude (weightedAmp z w) → normAmp (weightedAmp z w) ≤ P*l^16 →
      normAmp (weightedAmp z (fun k => (w k)⁻¹)) ≤ P*(l⁻¹)^16 →
      FlightFrameLaunch c T l R D z := by
  obtain ⟨A,hA,hCrop⟩ := flight_frame_crop c hb
  obtain ⟨B,hB,hOrders⟩ := flight_frame_orders c hb
  let Q := R*P
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hR hP
  let D := max (A*Q) (B*Q)
  have hAD : A*Q ≤ D := le_max_left ..
  have hBD : B*Q ≤ D := le_max_right ..
  refine ⟨D,(one_le_mul_of_one_le_of_one_le hA hQ).trans hAD,?_⟩
  intro l T z hl hT hI hz hUnit w hzw hPos hNeg
  have hR₀ := zero_le_one.trans hR
  have hx := mapValid T.continuous.2 hz
  have hn : normAmp (T.inverse z) ≤ R := by
    exact (hI.direct hz).trans_eq (by rw [hUnit,mul_one])
  have hn' := hn.trans (le_mul_of_one_le_right hR₀ hP)
  obtain ⟨hp,hp'⟩ := hT.inverse 8 (by decide) le_rfl hz hzw
  obtain ⟨hm,hm'⟩ := flight_frame_negative hb.le hR₀ hI (j := 8) (by decide) le_rfl hz
  have hpQ := (hp'.trans (mul_le_mul_of_nonneg_left hPos hR₀)).trans_eq (mul_assoc R P _).symm
  have hmQ := (hm'.trans (mul_le_mul_of_nonneg_left hNeg hR₀)).trans_eq (mul_assoc R P _).symm
  obtain ⟨hCore,hRound,_,hInv,hInv',hErr,hEnergy⟩ :=
    hCrop hl hQ hx hn' hp hpQ hm hmQ
  let S := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let v := S.indicator (T.inverse z)
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hv := annulus_indicator_valid hS hx
  have hvn := (annulus_indicator_contracts hS hx).trans hn
  have he : weightedAmp v w = S.indicator (weightedAmp (T.inverse z) w) := by
    funext k
    by_cases hk : k ∈ S <;> simp [v,weightedAmp,hk]
  have hwv : Amplitude (weightedAmp v w) := he.symm ▸ annulus_indicator_valid hS hp
  have hwn : normAmp (weightedAmp v w) ≤ Q*l^16 := by
    rw [he]
    exact (annulus_indicator_contracts hS hp).trans hpQ
  obtain ⟨_,he₀,he₁⟩ := hOrders hl hQ hv
    (hvn.trans (le_mul_of_one_le_right hR₀ hP)) hwv hwn
  have hl₀ := zero_le_one.trans hl
  exact ⟨hCore,(norm_congr hRound).trans_le hvn,hInv,hInv'.trans hAD,
    he₀.trans (mul_le_mul_of_nonneg_right hBD hl₀),
    he₁.trans (mul_le_mul_of_nonneg_right hBD (pow_nonneg hl₀ _)),
    hErr.trans (mul_le_mul_of_nonneg_right hAD (by positivity)),
    (hOrders hl hQ hx hn' hp hpQ).1,
    hEnergy.trans (mul_le_mul_of_nonneg_right hAD (by positivity))⟩

end QG.Scalar.Fields
