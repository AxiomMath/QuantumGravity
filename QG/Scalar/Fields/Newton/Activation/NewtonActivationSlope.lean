import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg
import QG.Scalar.Fields.Newton.Activation.NewtonAverageSlope
import QG.Scalar.Fields.Newton.Activation.NewtonConeSlope

/-! A uniform exterior slope from each of the seven measured centres. -/

noncomputable section

namespace QG.Scalar.Fields

open private strongProfile_range from QG.Scalar.Fields.Transfers.MovingOrderedWaitStrongGuard
open private softLambda softGamma softAngle softDenominator
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

private theorem strong_abs (t : ℝ) : |movingOrderedWait_strongProfile t| ≤ 1 := by
  rw [abs_of_nonneg (strongProfile_range _).1]
  exact (strongProfile_range _).2

private theorem transition_abs (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem abs_product_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem abs_newtonActivationSymbol_le (a ε : ℝ) (p : Fin 7 → ℝ) :
    |newtonActivationSymbol a ε p| ≤ 1 :=
  abs_product_one (abs_product_one (abs_product_one (strong_abs _)
    (transition_abs _)) (transition_abs _)) (Real.abs_sin_le_one _)

private theorem activation_product {u v w z : ℝ} (hw : |w| ≤ 1) (hv : |v| ≤ 1) :
    |u*v - w*z| ≤ |u-w| + |v-z| := by
  rw [show u*v - w*z = (u-w)*v + w*(v-z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hv)
    (mul_le_of_le_one_left (abs_nonneg _) hw)

/-- The loss in the tolerance is exactly its reciprocal. The bound is
linear in the centre and independent of the occupation, the stage and
the measurable taper used to form the seven readings. -/
theorem newton_activation_slope {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ P p : Fin 7 → ℝ, 0 ≤ P 2 → 0 ≤ p 2 →
      |newtonActivationSymbol a ε P - newtonActivationSymbol a ε p| ≤
        K * (1 + ε⁻¹) * (1 + ‖p‖) * ‖P - p‖ := by
  obtain ⟨T,hT,hStep⟩ := newton_transition_slope
  obtain ⟨M,hM,hCone⟩ := newton_cone_slope hT hStep
  obtain ⟨C,hC,hAvg⟩ := newton_average_slope ha
  refine ⟨T / a / 39 + T * 8 / a + M + C * 2, by positivity, ?_⟩
  intro ε hε P p hP hp
  let d := ‖P - p‖
  let W := (1 + ε⁻¹) * (1 + ‖p‖) * d
  have hε₁ : 1 ≤ 1 + ε⁻¹ := le_add_of_nonneg_right (by positivity)
  have hW : (1 + ‖p‖) * d ≤ W := by
    rw [show W = _ from mul_assoc (1 + ε⁻¹) (1 + ‖p‖) d]
    exact le_mul_of_one_le_left (by unfold d; positivity) hε₁
  have hd : d ≤ W :=
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg p))).trans hW
  have hD (i : Fin 7) : |P i - p i| ≤ d := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (P - p) i
  have hStrong : |movingOrderedWait_strongProfile (P 0 / a) -
      movingOrderedWait_strongProfile (p 0 / a)| ≤ T / a / 39 * W := by
    unfold movingOrderedWait_strongProfile
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    refine (hStep _ _).trans ?_
    rw [show (P 0 / a - 25) / 39 - (p 0 / a - 25) / 39 = (P 0 - p 0) / a / 39 by ring,
      abs_div, abs_div, abs_of_pos ha, abs_of_pos (by norm_num : 0 < (39:ℝ))]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ((hD _).trans hd) ha.le)
        (by norm_num : 0 ≤ (39:ℝ))) hT).trans_eq (by ring)
  have hLambda : |softLambda a (P 1) - softLambda a (p 1)| ≤ T * 8 / a * W := by
    unfold softLambda
    refine (hStep _ _).trans ?_
    rw [show 8 * P 1 / a - 1 - (8 * p 1 / a - 1) = 8 * (P 1 - p 1) / a by ring,
      abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : 0 < (8:ℝ))]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hD _).trans hd) (by norm_num : 0 ≤ (8:ℝ))) ha.le)
      hT).trans_eq (by ring)
  have hAngle := hAvg (P 3) (P 2) (p 3) (p 2) hP hp
  have hp₃ : |p 3| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p 3
  have hAngle' : C * (1 + |p 3|) * (|P 3 - p 3| + |P 2 - p 2|) ≤ C * 2 * W := by
    calc
      _ ≤ C * (1 + ‖p‖) * (d+d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hp₃) hC)
          (add_le_add (hD 3) (hD 2)) (by positivity) (by positivity)
      _ = C * 2 * ((1 + ‖p‖) * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  have hGamma := hCone hε P p
  dsimp only at hGamma
  unfold newtonActivationSymbol
  refine (activation_product (abs_product_one
    (abs_product_one (strong_abs _) (transition_abs _)) (transition_abs _))
    (Real.abs_sin_le_one _)).trans ?_
  refine (add_le_add ((activation_product (abs_product_one (strong_abs _) (transition_abs _))
    (transition_abs _)).trans (add_le_add ((activation_product (strong_abs _)
      (transition_abs _)).trans (add_le_add hStrong hLambda)) hGamma))
        (hAngle.trans hAngle')).trans_eq ?_
  unfold W d
  ring

end QG.Scalar.Fields
