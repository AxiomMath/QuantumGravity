import QG.Scalar.Laboratory.Newton.Shear.NewtonThirdCut
import QG.Scalar.Laboratory.Newton.Shear.NewtonThirdForm
import QG.Scalar.Laboratory.Newton.Shear.NewtonThirdPrices

/-! The third term must still be included when the norm of the
incident vector grows with L. Keep its low spectral part in the
tangent and pay the complement by the available graph order. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {E : Spectrum H}

private theorem retain_third (hE : E.nonnegative) {h m M A B r : ℝ}
    (hh : 0 < h) (hm : 0 ≤ m) (hr : 1 ≤ r) {v y q z : H.E}
    (hy : Graph (E.power 320) v y)
    (hq : E.graphBound 16 q B)
    (form : ∀ w, Graph (E.power (320+320)) v w → |(⟪w,q⟫_ℂ).im| ≤ h*M*‖y‖^2)
    (hz : E.graphBound m z A) (hp : r^(320:ℝ)*A ≤ ‖y‖) (hB : ‖y‖ ≤ B) :
    ∃ u : H.E, E.graphBound 16 (q+u) (B+B) ∧
      (∀ w, Graph (E.power (320+320)) v w → |(⟪w,q+u⟫_ℂ).im| ≤ h*(M+h⁻¹)*‖y‖^2) ∧
      ‖z-u‖ ≤ (r^m)⁻¹ * A := by
  obtain ⟨u,⟨a,ha,haN⟩,⟨b,hb,hbN⟩,dist⟩ :=
    newton_third_cut hE (by norm_num : (16:ℝ) ≤ 320) hm hr hz
  have h16 : E.graphBound 16 u B := ⟨b,hb,hbN.trans (hp.trans hB)⟩
  have h320 : E.graphBound 320 u ‖y‖ := ⟨a,ha,haN.trans hp⟩
  obtain ⟨size,test⟩ := newton_third_form hE hh hy hq form h16 h320
  exact ⟨u,size,test,dist⟩

/-- The order-70 graph pays the tail at shifted energy L^(1/320).
The two independent absolute errors allow for removing the number
clip and expanding the remaining masked shells. -/
theorem newton_third_projection (hE : E.nonnegative) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ L : ℝ in atTop, ∀ {M : ℝ} {v y q z : H.E}, Graph (E.power 320) v y →
      ‖y‖ ≤ L^(1/4:ℝ) → E.graphBound 16 q (L/2) →
      (∀ w, Graph (E.power (320+320)) v w → |(⟪w,q⟫_ℂ).im| ≤ h*M*‖y‖^2) →
      E.graphBound 70 z (L⁻¹ * ‖y‖ / 64) →
      ∀ (P : Op H), (∀ x, ‖P x‖ ≤ ‖x‖) → ∀ (U : Unitary H H) (a b x : H.E),
      ‖P (x-b)‖ ≤ L^(-17/16:ℝ) → ‖P (b - U (a + (q+z)))‖ ≤ L^(-17/16:ℝ) →
      ∃ Q, E.graphBound 16 Q L ∧
        (∀ w, Graph (E.power (320+320)) v w → |(⟪w,Q⟫_ℂ).im| ≤ h*(M+h⁻¹)*‖y‖^2) ∧
        ‖P (x - U (a + Q))‖ ≤ L^(-31/32:ℝ)/8 := by
  filter_upwards [newton_third_colour] with L price M v y q z hy hN hq form hz P hP U a b x hx hb
  obtain ⟨hr,hp,hB,tail⟩ := price (norm_nonneg _) hN
  obtain ⟨u,hu,huForm,hTail⟩ := retain_third hE hh (by norm_num) hr hy hq form hz hp hB
  rw [add_halves] at hu
  refine ⟨q+u,hu,huForm,?_⟩
  have err : ‖P (U (a + (q+z)) - U (a + (q+u)))‖ ≤ ‖z-u‖ := by
    refine (hP _).trans_eq ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
  rw [← sub_add_sub_cancel x b,← sub_add_sub_cancel b (U (a + (q+z))),
    ← add_assoc,map_add,map_add]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hx hb))
    (err.trans hTail)).trans ?_)
  rwa [← two_mul]

/-- A signed dyad carries one more inverse scale on its quadratic
and third terms. Order 40 then suffices on the actual incident ball. -/
theorem newton_third_row (hE : E.nonnegative) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ L : ℝ in atTop, ∀ {M D : ℝ} {v y q z : H.E}, Graph (E.power 320) v y →
      ‖y‖ ≤ (1 + L^(1/(16*320):ℝ))^(320:ℝ) * D → D ≤ L^(1/64:ℝ) →
      E.graphBound 16 q (L/20) →
      (∀ w, Graph (E.power (320+320)) v w → |(⟪w,q⟫_ℂ).im| ≤ h*M*‖y‖^2) →
      E.graphBound 40 z (L^(-63/64:ℝ) * ‖y‖) →
      ∀ (U : Unitary H H) (a x : H.E), ‖x - U (a + L⁻¹ • (q+z))‖ ≤ L^(-2:ℝ) →
      ∃ Q, E.graphBound 16 Q (L/10) ∧
        (∀ w, Graph (E.power (320+320)) v w → |(⟪w,Q⟫_ℂ).im| ≤ h*(M+h⁻¹)*‖y‖^2) ∧
        ‖x - U (a + L⁻¹ • Q)‖ ≤ L^(-255/128:ℝ) := by
  filter_upwards [newton_third_middle,eventually_gt_atTop (0:ℝ)]
    with L price hL M D v y q z hy hN hD hq form hz U a x hx
  obtain ⟨hr,hp,hB,tail⟩ := price (norm_nonneg _) hN hD
  obtain ⟨u,hu,huForm,hTail⟩ := retain_third hE hh (by norm_num) hr hy hq form hz hp hB
  rw [show L/20 + L/20 = L/10 by ring] at hu
  refine ⟨q+u,hu,huForm,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (a + L⁻¹ • (q+z))) _).trans ?_
  rw [← map_sub,LinearIsometryEquiv.norm_map,add_sub_add_left_eq_sub,← smul_sub,
    add_sub_add_left_eq_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le)]
  exact (add_le_add hx (mul_le_mul_of_nonneg_left hTail (inv_nonneg.mpr hL.le))).trans tail

end QG.Scalar.Laboratory
