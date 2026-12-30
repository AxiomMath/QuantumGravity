import QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

/-! Arbitrary-order signed expansions for the inverse propagation. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel
open private inverse_expansion from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false

/-- The signed expansion passes to the inverse when the inverse leading
map preserves joint columns. -/
theorem ForwardExpansion.symm {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {U V : ℕ → Unitary H H} (h : ForwardExpansion E L U V)
    (hL : Tendsto L atTop atTop)
    (hV : ∀ u, JointColumn E L u → JointColumn E L (fun n => (V n).symm (u n))) :
    ForwardExpansion E L (fun n => (U n).symm) (fun n => (V n).symm) := by
  intro v hv a ha
  let w (n : ℕ) := (V n).symm (v n)
  have hw : JointColumn E L w := hV _ hv
  obtain ⟨r, hr, hStep⟩ := h w hw (a+2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (a+2)
  obtain ⟨p, hp, hApprox⟩ := inverse_expansion hL hV h k r hr
  have hNeg : JointColumn E L (fun n => -(p n)) := by
    simpa only [neg_one_smul] using hp.smul (q := fun _ => (-1 : ℂ)) zero_le_one
      (Eventually.of_forall fun _ => by simp)
  refine ⟨fun n => -(p n), hNeg, ?_⟩
  filter_upwards [hStep, hApprox, hL.eventually_ge_atTop 2,
    hL.eventually_ge_atTop ((k : ℝ)+1)] with n hStep hApprox hTwo hLarge
  have hn : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hTwo
  have hn₀ := zero_lt_one.trans_le hn
  have he : V n (w n) = v n := (V n).apply_symm_apply _
  rw [he] at hStep
  change ‖(U n).symm (v n) - (w n - (L n : ℂ)⁻¹ • -(p n))‖ ≤ L n ^ (-a)
  rw [← (U n).norm_map ((U n).symm (v n) - (w n - (L n : ℂ)⁻¹ • -(p n))),
    map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
  rw [show U n (w n - (L n : ℂ)⁻¹ • -p n) - v n =
      U n (w n) - (v n - (L n : ℂ)⁻¹ • r n) +
        (L n : ℂ)⁻¹ • (U n (p n) - r n) by
      rw [map_sub, map_smul, map_neg, smul_neg, smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn₀.le]
  have hScaled : (L n)⁻¹ * ‖U n (p n) - r n‖ ≤ L n ^ (-(a+1)) := calc
    _ ≤ (L n)⁻¹ * (((k : ℝ)+1) * L n ^ (1-(k : ℝ))) :=
      mul_le_mul_of_nonneg_left hApprox (inv_nonneg.mpr hn₀.le)
    _ ≤ (L n)⁻¹ * (L n * L n ^ (1-(k : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hn₀.le _))
        (inv_nonneg.mpr hn₀.le)
    _ = L n ^ (1-(k : ℝ)) := by rw [← mul_assoc, inv_mul_cancel₀ hn₀.ne', one_mul]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ ≤ L n ^ (-(a+1)) + L n ^ (-(a+1)) :=
      add_le_add (hStep.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))) hScaled
    _ = 2 * L n ^ (-(a+1)) := by ring
    _ ≤ L n * L n ^ (-(a+1)) := mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hn₀.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one (L n)]
      rw [← Real.rpow_add hn₀, show (1 : ℝ) + -(a+1) = -a by ring]

end QG.Scalar.Dynamics.Einstein
