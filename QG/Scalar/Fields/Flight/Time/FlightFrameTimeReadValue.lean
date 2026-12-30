import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGradient
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeReading
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeReality
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePreimage
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeCutPair

/-! Quantitative recovery of the real angular Fourier gradient by
a band-limited amplitude test of the signed tangent. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1900000

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants}

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

private theorem timeReadValue_real (B : StationaryEnergy c) (i : Slot) (a : Axis)
    (y : Amp) (g : FourierLp) (q : Phase) :
    flightFrameTimeReading i a (g + flightFrameJ g) (q,fderiv ℝ B.w (coordinates 2 y) q) =
      2 * (⟪g,flightFrameTimeGradient B i y a q⟫_ℂ).re := by
  obtain ⟨_,_,read⟩ := flight_frame_time_reading i a
  rw [(read _).2.1,flight_frame_time_reality]
  cases i <;> rfl

theorem flight_frame_time_read_value (B : StationaryEnergy c) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C ≥ (0:ℝ), ∀ (i : Slot) (a : Axis) (y : Amp),
    ‖flightFrameTimeGradient B i y a‖ ≤ K →
    ∀ {l M : ℝ}, 2 ≤ l → 0 ≤ M → ∀ (n : ℕ) (g : FourierLp) (u : amplitudeSpace),
    ‖g‖ ≤ M →
    let b := Real.sqrt c.hbar / Real.sqrt 2
    (∀ w : Amp, SmoothEnergy w → let q := coordinates 2 (vectorField w)
      |2 * (pairAmp (flightFrameRestore c l ((l^2:ℝ) • u)) w).re + b*l *
        flightFrameTimeReading i a (g + flightFrameJ g) (q,fderiv ℝ B.w (coordinates 2 y) q)| ≤
        M * (l⁻¹)^(3*n) * (xNorm 2 (vectorField w) + xNorm 3 w)) →
    ∀ v, AmpCore c v →
      |(⟪g,flightFrameTimeGradient B i y a (coordinates 2 v)⟫_ℂ).re +
        c.hbar / b * l * (⟪ampLp (toAmp c v),flightFrameTimeCut c l u⟫_ℂ).im| ≤
        C * M * (xNorm 2 v + normAmp (toAmp c v)) * (l⁻¹)^n := by
  obtain ⟨D,hD,pre⟩ := flight_frame_time_preimage c
  let b := Real.sqrt c.hbar / Real.sqrt 2
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr c.quantum) (by positivity)
  have hD₀ := zero_le_one.trans hD
  refine ⟨K*D + (1+D)/(2*b),by positivity,?_⟩
  intro i a y hG l M hl hM n g u hg _ price v hv
  have hl₁ : 1 ≤ l := one_le_two.trans hl
  have hl₀ := zero_lt_one.trans_le hl₁
  let t := (l⁻¹)^n
  have ht : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl₁)
  obtain ⟨w,hw,he,hd,hv',hw'⟩ := pre hv ht ht₁
  let z := vectorField w
  let G := flightFrameTimeGradient B i y a
  let P := fun x => (⟪g,G (coordinates 2 x)⟫_ℂ).re
  let R := (⟪ampLp (toAmp c v),flightFrameTimeCut c l u⟫_ℂ).im
  let X := xNorm 2 v + normAmp (toAmp c v)
  have hx := xNorm_nonneg 2 v
  have ha : 0 ≤ normAmp (toAmp c v) := Real.sqrt_nonneg _
  have hvX : xNorm 2 v ≤ X := le_add_of_nonneg_right ha
  have haX : normAmp (toAmp c v) ≤ X := le_add_of_nonneg_left hx
  have hX := hx.trans hvX
  have hz : SmoothEnergy z := tangent_vectorField_smooth hw
  have disc : |P v - P z| ≤ K*D*M*X*t := by
    have diff : P v - P z = (⟪g,G (coordinates 2 (v-z))⟫_ℂ).re := by
      rw [coordinates_sub (hv.1 2) (hz 2),map_sub,inner_sub_right,Complex.sub_re]
    rw [diff]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h₀ := coordinates_norm_le_xNorm (x_sub (hv.1 2) (hz 2))
    calc
      _ ≤ M * (K * (D*t*X)) := mul_le_mul hg
        ((G.le_of_opNorm_le hG _).trans (mul_le_mul_of_nonneg_left
          (h₀.trans (hd.trans (mul_le_mul_of_nonneg_left haX (by positivity)))) hK))
        (norm_nonneg _) hM
      _ = _ := by ring
  have hcost : t^2 * (xNorm 2 z + xNorm 3 w) ≤ (1+D)*X := by
    rw [mul_add,add_mul,one_mul]
    refine add_le_add ((mul_le_of_le_one_left (xNorm_nonneg ..)
      (pow_le_one₀ ht.le ht₁)).trans (hv'.trans hvX)) ?_
    calc
      _ ≤ t^2 * (D*(t⁻¹)^2*xNorm 2 v) := mul_le_mul_of_nonneg_left hw' (sq_nonneg _)
      _ = D * xNorm 2 v := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hvX hD₀
  have hz' : |P z + c.hbar / b * l * R| ≤ (1+D)/(2*b)*M*X*t := by
    have h := price w hw
    dsimp only at h
    rw [flight_frame_time_cut_pair c l u hv he,timeReadValue_real] at h
    have eq : 2*b*l * (P z + c.hbar / b * l * R) =
        2 * (c.hbar * l^2 * R) + b*l * (2 * P z) := by field_simp; ring
    refine le_of_mul_le_mul_left ?_ (show 0 < 2*b by positivity)
    calc
      _ ≤ 2*b*l * |P z + c.hbar / b * l * R| :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl₁) (abs_nonneg _)
      _ = |2 * (c.hbar * l^2 * R) + b*l * (2 * P z)| := by
        rw [← eq,abs_mul,abs_of_pos (show 0 < 2*b*l by positivity)]
      _ ≤ M * (l⁻¹)^(3*n) * (xNorm 2 z + xNorm 3 w) := h
      _ = M * t * (t^2 * (xNorm 2 z + xNorm 3 w)) := by
        rw [mul_comm 3 n,pow_mul]; unfold t; ring
      _ ≤ M * t * ((1+D)*X) := mul_le_mul_of_nonneg_left hcost (by positivity)
      _ = _ := by field_simp
  change |P v + c.hbar / b * l * R| ≤ _ * M * X * t
  rw [show P v + c.hbar / b * l * R = P v - P z + (P z + c.hbar / b * l * R) by ring]
  exact (abs_add_le _ _).trans ((add_le_add disc hz').trans_eq (by ring))

end QG.Scalar.Fields
