import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false

/-- Compose two forward expansions by expanding the second wait on the
first corrected column and transporting the first correction by the second leading map. -/
theorem ForwardExpansion.trans {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {U V U' V' : ℕ → Unitary H H}
    (h : ForwardExpansion E L U V) (h' : ForwardExpansion E L U' V')
    (hL : Tendsto L atTop atTop)
    (hV : ∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n)))
    (hV' : ∀ v, JointColumn E L v → JointColumn E L (fun n => V' n (v n))) :
    ForwardExpansion E L (fun n => (U n).trans (U' n)) (fun n => (V n).trans (V' n)) := by
  intro z hz a ha
  have ha' : 0 < a + 1 := add_pos ha zero_lt_one
  obtain ⟨u, hu, hErr⟩ := h z hz (a + 1) ha'
  let y (n : ℕ) := V n (z n) - (L n : ℂ)⁻¹ • u n
  have hy : JointColumn E L y := (hV _ hz).sub (inverse_scale_column hL hu)
  obtain ⟨q, hq, hErr'⟩ := h' y hy (a + 1) ha'
  have hNeg : JointColumn E L (fun n => -q n) := by
    simpa only [neg_one_smul] using hq.smul (q := fun _ => (-1 : ℂ)) zero_le_one
      (.of_forall fun _ => by simp)
  refine ⟨fun n => V' n (u n) + q n, ?_, ?_⟩
  · simpa only [sub_neg_eq_add] using (hV' _ hu).sub hNeg
  · filter_upwards [hL.eventually_ge_atTop 2, hErr, hErr'] with n hLn h₁ h₂
    have hPos : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hLn
    have hCompose : V' n (y n) - (L n : ℂ)⁻¹ • q n =
        V' n (V n (z n)) - (L n : ℂ)⁻¹ • (V' n (u n) + q n) := by
      dsimp only [y]
      rw [map_sub, map_smul, smul_add, sub_sub]
    simp only [LinearIsometryEquiv.trans_apply]
    rw [← hCompose]
    calc
      _ ≤ ‖U' n (U n (z n)) - U' n (y n)‖ +
          ‖U' n (y n) - (V' n (y n) - (L n : ℂ)⁻¹ • q n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L n ^ (-(a + 1)) + L n ^ (-(a + 1)) := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact add_le_add h₁ h₂
      _ = 2 * L n ^ (-(a + 1)) := by ring
      _ ≤ L n * L n ^ (-(a + 1)) :=
        mul_le_mul_of_nonneg_right hLn (Real.rpow_nonneg hPos.le _)
      _ = L n ^ (-a) := by
        nth_rw 1 [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hPos, show (1 : ℝ) + -(a + 1) = -a by ring]

end QG.Scalar.Dynamics.Einstein
