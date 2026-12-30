import QG.Scalar.Fields.Flight.Columns.FlightFrameNear
import QG.Scalar.Fields.Flight.Columns.FlightFrameNeighbour
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpread
import QG.Scalar.Fields.Flight.Columns.FlightFrameInfra
import QG.Scalar.Fields.Flight.Columns.FlightFrameScalar
import QG.Scalar.Fields.Flight.Columns.FlightFrameCone
import QG.Scalar.Fields.Flight.Columns.FlightFrameBand
import QG.Scalar.Fields.Flight.Grazing.FlightFrameRim

/-! A simultaneous bound at each date of the projected Cartesian series.
The first tensor can have arbitrary polarization. Only the polynomial
of degree zero in the inverse scale has to have zero scalar slot. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- The actual projected Fourier series at one moving centre. -/
def FlightFrameSeries (n : ℕ) (S : ℕ × ℕ → ℝ) (l : ℝ) (y p : Space3) (z : Amp) : Prop :=
  Amplitude z ∧
  ∃ (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
    (g : ℕ → Component → 𝓢(Space3, ℂ)) (f : Component → 𝓢(Space3, ℂ)),
    q 0 sc = 0 ∧
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) ∧
    (∀ a x, f a x = pilotGrazingSeries l y p Z q n a x) ∧
    ∀ᵐ k ∂volume, z k = radialMeshFibreProjection k (fun a => faceFlatComplexFourier (f a) k)

theorem flight_frame_packet {b : ℝ} (hb : 0 < b)
    (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) :
    ∃ P ≥ (1:ℝ), ∀ {l : ℝ} {y p : Space3} {z : Amp}, 16 ≤ l →
      1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → FlightFrameSeries n S l y p z →
      let r := l * Real.sqrt l
      let w := fun k : Space3 => (1+b*‖k‖)^8
      0 < r ∧ 2*r ≤ ‖l^2 • p‖ ∧
      (∀ a, (∫ k in {k : Space3 | r ≤ ‖k-l^2 • p‖}, ‖z k a‖^2) ≤ (P*l⁻¹)^2) ∧
      FlightFrameNear y (P*l⁻¹) (P*(Real.sqrt l)⁻¹) z ∧
      normAmp z ≤ P ∧
      Amplitude (weightedAmp z w) ∧ normAmp (weightedAmp z w) ≤ P*l^16 ∧
      normAmp (weightedAmp z (fun k => (w k)⁻¹)) ≤ P*(l⁻¹)^16 ∧
      normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ P*(l⁻¹)^2 := by
  obtain ⟨M,hM,hMass⟩ := flight_frame_spread n S hS hb
  obtain ⟨D,hD,hLow⟩ := flight_frame_infra n S hS hb
  obtain ⟨E,hE,hScalar⟩ := flight_frame_scalar n S hS
  obtain ⟨A,hA,hCone⟩ := flight_frame_cone n S hS
  obtain ⟨J,hJ,hBand⟩ := flight_frame_band hb
  obtain ⟨C,hC,hNear⟩ := flight_frame_near
  let H := Real.sqrt (Fintype.card Component)
  let B := max E A
  let P := max (J*M) (max (H*D) (max (H*A) (max (H*M) (C*(M+B)))))
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hE₀ := zero_le_one.trans hE
  have hA₀ := zero_le_one.trans hA
  have hB : 0 ≤ B := hE₀.trans (le_max_left ..)
  have hC₀ := zero_le_one.trans hC
  have hM₀ := zero_le_one.trans hM
  have hD₀ := zero_le_one.trans hD
  have hJM : J*M ≤ P := le_max_left ..
  have hHD : H*D ≤ P := (le_max_left ..).trans (le_max_right ..)
  have hHA : H*A ≤ P := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hHM : H*M ≤ P :=
    (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have hCB : C*(M+B) ≤ P :=
    (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  refine ⟨P,(one_le_mul_of_one_le_of_one_le hJ hM).trans hJM,?_⟩
  intro l y p z hl hp₀ hp₁ hSeries r w
  obtain ⟨hz,Z,q,g,f,hq,hg,hf,he⟩ := hSeries
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 16).trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  have hL := inv_nonneg.mpr hl₀.le
  have hRoot := inv_nonneg.mpr (Real.sqrt_nonneg l)
  have hInv : l⁻¹ ≤ (Real.sqrt l)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hl₀) (Real.sqrt_le_iff.mpr ⟨hl₀.le,le_self_pow₀ hl₁ (by decide)⟩)
  have hAll (a) := hMass hl₁ y p Z q g hp₀ hp₁ hg a (f a) (hf a)
  obtain ⟨hm,hw,hw',hSmall⟩ := hBand hl₁ hM₀ f (fun a => (hAll a).2) hz he
  obtain ⟨hr,hsep,hs,hTail⟩ := hCone hl y p Z q g hp₀ hp₁ hg
  have hOut (a) := (hTail a (f a) (hf a)).1
  have hU : MeasurableSet {k : Space3 | r ≤ ‖k-l^2 • p‖} := by
    apply measurableSet_le measurable_const
    fun_prop
  obtain ⟨hNeg,hExt⟩ := flight_frame_rim hb.le
    (mul_nonneg hD₀ (pow_nonneg hL 16)) (mul_nonneg hA₀ hL) hU f
    (fun a => ⟨hLow hl₁ y p Z q g hp₀ hp₁ hg a (f a) (hf a), hOut a⟩) hz he
  refine ⟨hr,hsep,fun a => (hExt a).trans (pow_le_pow_left₀
    (mul_nonneg hH (mul_nonneg hA₀ hL))
    ((mul_assoc H A _).symm.le.trans (mul_le_mul_of_nonneg_right hHA hL)) 2),?_,
    hm.trans hJM,hw,hw'.trans (mul_le_mul_of_nonneg_right hJM (by positivity)),
    hNeg.trans ((mul_assoc H D _).symm.le.trans
      (mul_le_mul_of_nonneg_right hHD (pow_nonneg hL _))),
    hSmall.trans (mul_le_mul_of_nonneg_right hJM (sq_nonneg _))⟩
  have hSc := hScalar hl₁ y p Z q g hp₀ hp₁ hg hq (f sc) (hf sc)
  have hClose := hNear (κ := l^2) (y := y) (p := p) (H := M*l⁻¹)
    (sq_pos_of_pos hl₀) hr.le hM₀ (mul_nonneg hB hL) hp₀ f
    (fun a => ⟨(hAll a).1,(hAll a).2.1,(hOut a).trans (pow_le_pow_left₀ (mul_nonneg hA₀ hL)
      (mul_le_mul_of_nonneg_right (le_max_right E A) hL) _)⟩)
    (hSc.trans (pow_le_pow_left₀ (mul_nonneg hE₀ hL)
      (mul_le_mul_of_nonneg_right (le_max_left E A) hL) _)) he
  intro a
  obtain ⟨u,hu,hx,hk⟩ := hClose a
  refine ⟨u,hu,hx.trans (pow_le_pow_left₀ (mul_nonneg hH (mul_nonneg hM₀ hL))
    ((mul_assoc H M _).symm.le.trans (mul_le_mul_of_nonneg_right hHM hL)) 2),?_⟩
  refine hk.trans (pow_le_pow_left₀
    (mul_nonneg hC₀ (add_nonneg (mul_nonneg (div_nonneg hr.le (sq_nonneg l)) hM₀)
      (mul_nonneg hB hL))) ?_ 2)
  calc
    _ ≤ C * ((Real.sqrt l)⁻¹*M + B*(Real.sqrt l)⁻¹) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hs hM₀) (mul_le_mul_of_nonneg_left hInv hB)) hC₀
    _ = C*(M+B)*(Real.sqrt l)⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCB hRoot

end QG.Scalar.Fields
