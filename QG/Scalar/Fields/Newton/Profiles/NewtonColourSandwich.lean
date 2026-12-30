import QG.Scalar.Fields.Newton.Profiles.NewtonColourTransfer

/-! Exponential commutation through the two position tests in the
subtracted generator, with the polynomial cost used only on their errors. -/

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The middle commutator is needed only on the once tested input. -/
theorem newton_colour_sandwich {H : Hilbert} (G B Z : Op H) (v : H.E) {C δ μ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hμ : 0 ≤ μ) (hB : ‖B‖ ≤ 1) (hZ : ‖Z‖ ≤ C)
    (hErr : ∀ w, ‖G (B w) - B (G w)‖ ≤ δ * ‖G w‖)
    (hMid : ‖G (Z (B v)) - Z (G (B v))‖ ≤ μ * ‖G (B v)‖) :
    ‖G (B (Z (B v))) - B (Z (B (G v)))‖ ≤ (4*μ + 3*δ*C) * ‖G v‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hZ
  have hBv (u : H.E) : ‖B u‖ ≤ ‖u‖ :=
    (B.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) hB)
  have hZv (u : H.E) : ‖Z u‖ ≤ C * ‖u‖ :=
    (Z.le_opNorm u).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
  have hIn : ‖G (B v)‖ ≤ 2 * ‖G v‖ := by
    have h := (hErr v).trans (mul_le_of_le_one_left (norm_nonneg _) hδ')
    exact (norm_le_norm_sub_add (G (B v)) (B (G v))).trans
      ((add_le_add h (hBv _)).trans_eq (two_mul _).symm)
  have hOut : ‖G (Z (B v))‖ ≤ (μ+C) * ‖G (B v)‖ :=
    (norm_le_norm_sub_add _ (Z (G (B v)))).trans
      ((add_le_add hMid (hZv _)).trans_eq (add_mul _ _ _).symm)
  have hLeft := (hErr (Z (B v))).trans (mul_le_mul_of_nonneg_left hOut hδ)
  have hRight : ‖B (Z (G (B v))) - B (Z (B (G v)))‖ ≤ C * (δ * ‖G v‖) := by
    rw [← map_sub, ← map_sub]
    exact ((hBv _).trans (hZv _)).trans (mul_le_mul_of_nonneg_left (hErr v) hC)
  have hCentre : ‖B (G (Z (B v))) - B (Z (G (B v)))‖ ≤ μ * ‖G (B v)‖ := by
    rw [← map_sub]
    exact (hBv _).trans hMid
  calc
    _ ≤ δ * ((μ+C) * ‖G (B v)‖) + (μ * ‖G (B v)‖ + C * (δ * ‖G v‖)) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (B (G (Z (B v)))) _).trans (add_le_add hLeft
        ((norm_sub_le_norm_sub_add_norm_sub _ (B (Z (G (B v)))) _).trans
          (add_le_add hCentre hRight)))
    _ ≤ δ * ((μ+C) * (2 * ‖G v‖)) + (μ * (2 * ‖G v‖) + C * (δ * ‖G v‖)) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hδ' (mul_nonneg hμ (norm_nonneg (G v)))]

end QG.Scalar.Fields
