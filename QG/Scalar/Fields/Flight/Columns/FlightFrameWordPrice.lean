import QG.Scalar.Fields.Flight.Columns.FlightFrameWord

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

theorem FlightFrameWord.price {A : E → Op} (hA : FlightFrameWord I n A)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : FourierLp} {B : ℝ},
      FlightFrameMoment l p N u B →
        FlightFrameMoment l p m (A t u) (C*B*(l⁻¹)^(2*n)) := by
  induction hA generalizing m with
  | zero n =>
    refine ⟨0, 0, le_rfl, ?_⟩
    intro t ht l hl p hp hp' u B hu
    simpa only [zero_apply, zero_mul] using
      (FlightFrameMoment.zero (l := l) (p := p) (m := m))
  | @start A a n h =>
    obtain ⟨C, hC, hGain⟩ := h.moment m
    exact ⟨m + 2*n, C, zero_le_one.trans hC,
      fun _ _ _ hl p hp hp' _ _ hu => (hGain hl p hp hp' hu).1⟩
  | @lower A n j h hj ih =>
    obtain ⟨N, C, hC, hPrice⟩ := ih m
    refine ⟨N, C, hC, ?_⟩
    intro t ht l hl p hp hp' u B hu
    have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
    have hInv : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl₁)
    have hPow : (l⁻¹)^(2*n) ≤ (l⁻¹)^(2*j) :=
      pow_le_pow_of_le_one hInv (inv_le_one_of_one_le₀ hl₁) (Nat.mul_le_mul_left 2 hj)
    exact (hPrice t ht hl p hp hp' hu).mono
      (mul_le_mul_of_nonneg_left hPow (mul_nonneg hC hu.nonneg))
  | @add A A' n h g ih ig =>
    obtain ⟨N, C, hC, hPrice⟩ := ih m
    obtain ⟨N', C', hC', hPrice'⟩ := ig m
    refine ⟨max N N', C+C', add_nonneg hC hC', ?_⟩
    intro t ht l hl p hp hp' u B hu
    have hLeft := hPrice t ht hl p hp hp' (hu.lower (le_max_left N N'))
    have hRight := hPrice' t ht hl p hp hp' (hu.lower (le_max_right N N'))
    simpa only [add_apply, add_mul] using hLeft.add hRight
  | @scale A n h c hc ih =>
    obtain ⟨N, C, hC, hPrice⟩ := ih m
    refine ⟨N, C, hC, ?_⟩
    intro t ht l hl p hp hp' u B hu
    have hRes := hPrice t ht hl p hp hp' hu
    have hc' : ‖(c : ℂ)‖ ≤ 1 := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc
    simpa only [smul_apply] using
      (hRes.smul (c : ℂ)).mono (mul_le_of_le_one_left hRes.nonneg hc')
  | @position A n h f hf ih =>
    obtain ⟨N, C, hC, hPrice⟩ := ih m
    obtain ⟨D, hD, hMoments⟩ := hf.moments hI hK hKI m
    obtain ⟨F, _, hMultiplier⟩ := (FlightFrameAtInfinity.vanishing hf).multiplier hI hK hKI
    refine ⟨N, ‖radialAngularFactor‖ * D * C,
      mul_nonneg (mul_nonneg (norm_nonneg _) hD) hC, ?_⟩
    intro t ht l hl p hp hp' u B hu
    obtain ⟨d, hd, hi, he, hw, hBound⟩ := hMoments t ht
    obtain ⟨_, hMeas, hBounded, _⟩ := hMultiplier t ht
    have hRes := hPrice t ht hl p hp hp' hu
    have hPos := hRes.position ((by norm_num : (1 : ℝ) ≤ 2).trans hl) hMeas hBounded hd hi he hw
    refine hPos.mono ?_
    calc
      _ ≤ ‖radialAngularFactor‖ * D * (C*B*(l⁻¹)^(2*n)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)) hRes.nonneg
      _ = _ := by ring
  | @momentum A n h F b j hb ih =>
    obtain ⟨D, hD, hGain⟩ := hb.moment m
    obtain ⟨N, C, hC, hPrice⟩ := ih (m + 2*j)
    refine ⟨N, D*C, mul_nonneg (zero_le_one.trans hD) hC, ?_⟩
    intro t ht l hl p hp hp' u B hu
    have hRes := (hGain hl p hp hp' (hPrice t ht hl p hp hp' hu)).1
    simpa only [ContinuousLinearMap.comp_apply, Nat.mul_add, pow_add, mul_assoc] using hRes

end QG.Scalar.Fields
