import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBounds
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseFixedLeibniz

/-! Bounds for the weighted quadratic correction to a response curve. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A uniformly bounded bilinear correction retains the same growth powers
for the first three derivatives on the unit strength interval. -/
theorem ResponseCurveBound.bilinear {G D K u : ℝ} {x : ℝ → E}
    (h : ResponseCurveBound G D x u) (B : E →L[ℝ] E →L[ℝ] E)
    (hB : ‖B‖ ≤ K) (hG : 1 ≤ G) (hD : 0 ≤ D) (hu : |u| ≤ 1) :
    ResponseCurveBound G (8 * K * D^2) (fun t => B (x t) (x t)) u := by
  have hK := (norm_nonneg B).trans hB
  have hG₀ := zero_le_one.trans hG
  have hGG : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have hx := h.value.trans (mul_le_of_le_one_right hD hu)
  have hProd {a b : E} {p q : ℝ} (hp : ‖a‖ ≤ p) (hq : ‖b‖ ≤ q) :
      ‖B‖ * ‖a‖ * ‖b‖ ≤ K * p * q :=
    mul_le_mul (mul_le_mul hB hp (norm_nonneg _) hK) hq (norm_nonneg _)
      (mul_nonneg hK ((norm_nonneg _).trans hp))
  refine ⟨((B.contDiff.contDiffAt).comp u h.smooth).clm_apply h.smooth, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ ‖B‖ * ‖x u‖ * ‖x u‖ := B.le_opNorm₂ _ _
      _ ≤ K * D * (D * |u|) := hProd hx h.value
      _ = (K * D^2) * |u| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hK (sq_nonneg D)]) (abs_nonneg _)
  · calc
      _ ≤ 2 * ‖B‖ * ‖x u‖ * ‖iteratedDeriv 1 x u‖ :=
        response_bilinear_deriv_one B (h.smooth.of_le (by norm_num))
      _ = 2 * (‖B‖ * ‖x u‖ * ‖iteratedDeriv 1 x u‖) := by ring
      _ ≤ 2 * (K * D * D) := mul_le_mul_of_nonneg_left (hProd hx h.first) (by norm_num)
      _ ≤ _ := by nlinarith only [mul_nonneg hK (sq_nonneg D)]
  · calc
      _ ≤ 2 * ‖B‖ * ‖x u‖ * ‖iteratedDeriv 2 x u‖ + 2 * ‖B‖ * ‖iteratedDeriv 1 x u‖^2 :=
        response_bilinear_deriv_two B (h.smooth.of_le (by norm_num))
      _ = 2 * (‖B‖ * ‖x u‖ * ‖iteratedDeriv 2 x u‖) +
          2 * (‖B‖ * ‖iteratedDeriv 1 x u‖ * ‖iteratedDeriv 1 x u‖) := by ring
      _ ≤ 2 * (K * D * (D * G)) + 2 * (K * D * D) :=
        add_le_add (mul_le_mul_of_nonneg_left (hProd hx h.second) (by norm_num))
          (mul_le_mul_of_nonneg_left (hProd h.first h.first) (by norm_num))
      _ = 2 * (K * D^2) * G + 2 * (K * D^2) := by ring
      _ ≤ 2 * (K * D^2) * G + 2 * (K * D^2) * G :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hG)
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hK (sq_nonneg D)) hG₀]
  · calc
      _ ≤ 2 * ‖B‖ * ‖x u‖ * ‖iteratedDeriv 3 x u‖ +
          6 * ‖B‖ * ‖iteratedDeriv 1 x u‖ * ‖iteratedDeriv 2 x u‖ :=
        response_bilinear_deriv_three B h.smooth
      _ = 2 * (‖B‖ * ‖x u‖ * ‖iteratedDeriv 3 x u‖) +
          6 * (‖B‖ * ‖iteratedDeriv 1 x u‖ * ‖iteratedDeriv 2 x u‖) := by ring
      _ ≤ 2 * (K * D * (D * G^2)) + 6 * (K * D * (D * G)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hProd hx h.third) (by norm_num))
          (mul_le_mul_of_nonneg_left (hProd h.first h.second) (by norm_num))
      _ = 2 * (K * D^2) * G^2 + 6 * (K * D^2) * G := by ring
      _ ≤ 2 * (K * D^2) * G^2 + 6 * (K * D^2) * G^2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hGG (by positivity))
      _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
