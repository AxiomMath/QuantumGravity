import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftProduct
import QG.Scalar.Fields.Flight.Columns.FlightFrameWordPrice

/-! Every raw word has an applied left expansion to any prescribed
accuracy. Near an annular carrier the raw multiplier can be replaced
on the preceding raw word before the expansion is composed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

variable {A : E → Op} {a b : Space3 → ℂ}

private theorem frame_gain_power {l : ℝ} (hl : 2 ≤ l) (m j : ℕ) :
    (l⁻¹)^(m+2*j) ≤ (l⁻¹)^m := by
  have h := (show (1:ℝ) ≤ 2 by norm_num).trans hl
  exact pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans h))
    (inv_le_one_of_one_le₀ h) (Nat.le_add_right ..)

private theorem frame_start_fit (h : FlightFrameBandMultiplier a b n) :
    FlightFrameLeftFit I K m (fun _ _ => flightFrameMomentumOp a) := by
  obtain ⟨C,hC,hR⟩ := h.moment m
  have hB := FlightFrameLeftForm.momentum (I := I) (K := K) h.2.2.1 h.2.2.2.1
  refine ⟨_,hB.scale (flight_frame_inv_weight (2*n)),m+2*n,C,zero_le_one.trans hC,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [smul_apply]
  exact (hR hl p hp hp' hu).2.trans (mul_le_mul_of_nonneg_left
    (frame_gain_power hl m n) (mul_nonneg (zero_le_one.trans hC) hu.nonneg))

private theorem frame_momentum_fit (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hA : FlightFrameWord I n A) {j : ℕ} (hb : FlightFrameBandMultiplier a b j)
    (h : FlightFrameLeftFit I K m (fun t _ => A t)) :
    FlightFrameLeftFit I K m (fun t _ => flightFrameMomentumOp a ∘L A t) := by
  obtain ⟨F,hF,hE⟩ := h
  have ha := hb.2.2.1
  have hc := hb.2.2.2.1
  have hFit := hF.product hI hK hKI ha hc m
  obtain ⟨D,hD,hM⟩ := flight_frame_scaled_multiplier ha hc
  let T := fun (_ : E) (l : ℝ) => flightFrameMomentumOp (fun k => b ((l^2)⁻¹ • k))
  have hT (t : E) (_ : t ∈ K) (l : ℝ) (_ : 2 ≤ l) : ‖T t l‖ ≤ D := (hM _).2.2.1
  have hApprox := (hFit.prepend (hE.post hD hT)).scale (flight_frame_inv_weight (2*j))
  obtain ⟨C,hC,hBand⟩ := hb.moment m
  obtain ⟨N,B,hB,hPrice⟩ := hA.price hI hK hKI (m+2*j)
  have hC' := zero_le_one.trans hC
  refine hApprox.prepend ⟨N,C*B,mul_nonneg hC' hB,?_⟩
  intro t ht l hl p hp hp' u R hu
  have hv := hPrice t ht hl p hp hp' hu
  have hl₁ := (show (1:ℝ) ≤ 2 by norm_num).trans hl
  have hl₀ := zero_le_one.trans hl₁
  have hv' := hv.mono (mul_le_of_le_one_right (mul_nonneg hB hu.nonneg)
    (pow_le_one₀ (inv_nonneg.mpr hl₀) (inv_le_one_of_one_le₀ hl₁)))
  dsimp only
  rw [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,mul_assoc C B]
  exact (hBand hl p hp hp' hv').2.trans (mul_le_mul_of_nonneg_left
    (frame_gain_power hl m j) (mul_nonneg hC' hv'.nonneg))

theorem FlightFrameWord.fit (h : FlightFrameWord I n A)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    FlightFrameLeftFit I K m (fun t _ => A t) := by
  induction h with
  | zero => exact FlightFrameLeftForm.zero.fit
  | start h => exact frame_start_fit h
  | lower _ _ ih => exact ih
  | add _ _ ih ig => exact ih.add ig
  | @scale A n h c hc ih =>
    exact ih.scale (d := fun _ => (c:ℂ)) fun _ _ => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hc
  | position _ hf ih => exact ih.position hI hK hKI hf
  | momentum h hb ih => exact frame_momentum_fit hI hK hKI h hb ih

end QG.Scalar.Fields
