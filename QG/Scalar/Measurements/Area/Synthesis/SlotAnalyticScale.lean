import QG.Scalar.Measurements.Area.Synthesis.SlotGoodEvent

/-! Absorb the polynomial clipping and dimension losses into the
precision margins of the physical Gaussian estimates. -/

noncomputable section

open Filter Finset

namespace QG.Scalar.Measurements.Area.Synthesis

private theorem slot_half_exp {R : ℝ} (hR : 2 ≤ R) : Real.exp (-R/2) ≤ 1/2 := by
  have hTwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h
    exact h
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hR])
    _ ≤ _ := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact hTwo

theorem slotJetEnvelope_of_polynomial {A H d U R X : ℝ}
    (hU : 16 ≤ U) (hR : 12*U^2 ≤ R) (hA : 0 ≤ A) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hX : 1 ≤ X) (hAX : A ≤ X) (hHX : H ≤ X) (hdX : d ≤ X)
    (hPoly : 100*X^7 ≤ Real.exp U) : SlotJetEnvelope A H d U R := by
  have hX₀ : 0 ≤ X := by linarith only [hX]
  have hPow (m : ℕ) (hm : m ≤ 7) : X^m ≤ X^7 := pow_le_pow_right₀ hX hm
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hU₁ : 1 ≤ U := by linarith only [hU]
  have hU₂ : U ≤ U^2 := le_self_pow₀ hU₁ (by norm_num)
  have hR₀ : 0 ≤ R := by nlinarith only [hR, sq_nonneg U]
  have hUR : U ≤ R/5 := by linarith only [hU₂, hR, sq_nonneg U]
  have hUR' : U ≤ U^16*R/5 := hUR.trans (by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hR₀ (one_le_pow₀ hU₁)) (by norm_num))
  have hHalf : Real.exp (-R/2) ≤ 1/2 := slot_half_exp (by linarith only [hUR, hU])
  have hOrd : (100*X^7)*slotOrdinaryRadius R ≤ Real.exp (-R/2) := by
    calc
      _ ≤ Real.exp U * slotOrdinaryRadius R := mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
      _ ≤ _ := by
        rw [slotOrdinaryRadius, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hUR])
  have hMarked : (100*X^7)*slotMarkedRadius U R ≤ Real.exp (-(U^16*R)/2) := by
    calc
      _ ≤ Real.exp U * slotMarkedRadius U R := mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
      _ ≤ _ := by
        rw [slotMarkedRadius, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hUR'])
  have hFirst : d*(2*A)*(A/2+A^2)+(d*(2*A))^2*(A*H)/2 ≤ (100*X^7) := by
    calc
      _ ≤ X*(2*X)*(X/2+X^2)+(X*(2*X))^2*(X*X)/2 := by gcongr
      _ = X^3+2*X^4+2*X^6 := by ring
      _ ≤ _ := by
        linarith only [hPow 3 (by decide), hPow 4 (by decide), hPow 6 (by decide), pow_nonneg hX₀ 7]
  have hSecond : d*(A/2+A^2+d*(2*A)*(A*H)) ≤ (100*X^7) := by
    calc
      _ ≤ X*(X/2+X^2+X*(2*X)*(X*X)) := by gcongr
      _ = X^2/2+X^3+2*X^5 := by ring
      _ ≤ _ := by
        linarith only [hPow 2 (by decide), hPow 3 (by decide), hPow 5 (by decide), pow_nonneg hX₀ 7]
  have hThird : d^2*(A*H) ≤ 100*X^7 := by
    calc
      _ ≤ X^2*(X*X) := by gcongr
      _ = X^4 := by ring
      _ ≤ _ := by linarith only [hPow 4 (by decide), pow_nonneg hX₀ 7]
  have hFourth : A/2 + (A^2+(d*(2*A)*A+1)*H) ≤ 100*X^7 := by
    calc
      _ ≤ X/2 + (X^2+(X*(2*X)*X+1)*X) := by gcongr
      _ = 3*X/2+X^2+2*X^4 := by ring
      _ ≤ _ := by
        have h := hPow 1 (by decide)
        rw [pow_one] at h
        linarith only [h, hPow 2 (by decide), hPow 4 (by decide), pow_nonneg hX₀ 7]
  have hBasic : A*H ≤ 100*X^7 := by
    calc
      _ ≤ X*X := by gcongr
      _ = X^2 := by ring
      _ ≤ _ := by linarith only [hPow 2 (by decide), pow_nonneg hX₀ 7]
  have hSlot : 2*A+1 ≤ 100*X^7 := by
    have h := hPow 1 (by decide)
    rw [pow_one] at h
    linarith only [h, hAX, hX]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hSlot.trans hPoly⟩
  · unfold slotLinearEnvelope slotHessianEnvelope
    rw [show d*(2*A)*(A*slotOrdinaryRadius R/2+A^2*slotOrdinaryRadius R)+
        (d*(2*A))^2*(A*slotOrdinaryRadius R*H)/2 =
        (d*(2*A)*(A/2+A^2)+(d*(2*A))^2*(A*H)/2)*slotOrdinaryRadius R by ring]
    exact (mul_le_mul_of_nonneg_right hFirst (Real.exp_pos _).le).trans hOrd
  · unfold slotLinearEnvelope slotHessianEnvelope
    rw [show d*(A*slotOrdinaryRadius R/2+A^2*slotOrdinaryRadius R+
        d*(2*A)*(A*slotOrdinaryRadius R*H)) =
        (d*(A/2+A^2+d*(2*A)*(A*H)))*slotOrdinaryRadius R by ring]
    exact ((mul_le_mul_of_nonneg_right hSecond (Real.exp_pos _).le).trans hOrd).trans hHalf
  · unfold slotHessianEnvelope
    rw [show d^2*(A*slotOrdinaryRadius R*H) = (d^2*(A*H))*slotOrdinaryRadius R by ring]
    exact ((mul_le_mul_of_nonneg_right hThird (Real.exp_pos _).le).trans hOrd).trans hHalf
  · unfold slotMarkedEnvelope
    rw [show A*slotMarkedRadius U R/2+(A^2*slotMarkedRadius U R+
        (d*(2*A)*(A*slotMarkedRadius U R)+slotMarkedRadius U R)*H) =
        (A/2+(A^2+(d*(2*A)*A+1)*H))*slotMarkedRadius U R by ring]
    exact (mul_le_mul_of_nonneg_right hFourth (Real.exp_pos _).le).trans hMarked
  · rw [show A*slotMarkedRadius U R*H = (A*H)*slotMarkedRadius U R by ring]
    exact (mul_le_mul_of_nonneg_right hBasic (Real.exp_pos _).le).trans hMarked
  · unfold slotHessianEnvelope
    rw [show A*slotOrdinaryRadius R*H = (A*H)*slotOrdinaryRadius R by ring]
    exact ((mul_le_mul_of_nonneg_right hBasic (Real.exp_pos _).le).trans hOrd).trans
      (hHalf.trans (by norm_num))
  · have hGap : U - U^5 ≤ -U^4 := by
      have hPow₄ : U ≤ U^4 := le_self_pow₀ hU₁ (by norm_num)
      nlinarith only [hPow₄, mul_le_mul_of_nonneg_right hU (pow_nonneg hU₀ 4)]
    calc
      _ ≤ Real.exp U * Real.exp (-U^5) :=
        mul_le_mul_of_nonneg_right ((show 2*A ≤ 2*A+1 by linarith).trans (hSlot.trans hPoly))
          (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hGap

theorem slot_polynomial_slack (q : ℕ) : ∀ᶠ U : ℝ in atTop, 100*(U^q)^7 ≤ Real.exp U := by
  have h := (Real.isLittleO_pow_exp_atTop (n := q*7)).bound (show (0 : ℝ) < 1/100 by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ), h] with U hU hB
  rw [← pow_mul]
  change ‖U^(q*7)‖ ≤ _ at hB
  rw [Real.norm_of_nonneg (pow_nonneg hU _), Real.norm_of_nonneg (Real.exp_pos _).le] at hB
  linarith only [hB]

end QG.Scalar.Measurements.Area.Synthesis
