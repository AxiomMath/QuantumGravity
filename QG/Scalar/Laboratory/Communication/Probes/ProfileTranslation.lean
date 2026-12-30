import QG.Scalar.Fields.SplitStress.LabSplitTranslate
import QG.Geometry.Constraints.Translations

/-! Directional translation of compactly supported Schwartz profiles. -/

noncomputable section

open Filter LineDeriv Metric Set SchwartzMap
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Test Space3)
open private lineDeriv_comm from QG.Geometry.Constraints.Translations

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem profile_iteratedLineDeriv_comm (u : Test) (e : Space3) {n : ℕ}
    (v : Fin n → Space3) :
    iteratedLineDerivOp v (lineDerivOp e u) = lineDerivOp e (iteratedLineDerivOp v u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih, lineDeriv_comm]

private theorem profile_iteratedFDeriv_lineDeriv (u : Test) (e : Space3) (n : ℕ) (z : Space3) :
    iteratedFDeriv ℝ n (⇑(lineDerivOp e u)) z =
      fderiv ℝ (iteratedFDeriv ℝ n (⇑u)) z e := by
  ext v : 1
  rw [← iteratedLineDerivOp_eq_iteratedFDeriv, profile_iteratedLineDeriv_comm,
    lineDerivOp_apply_eq_fderiv,
    ← fderiv_continuousMultilinear_apply_const_apply
      ((u.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n) z)]
  have hFun : ⇑(iteratedLineDerivOp v u) = fun y => iteratedFDeriv ℝ n (⇑u) y v :=
    funext fun _ => iteratedLineDerivOp_eq_iteratedFDeriv
  rw [hFun]

private theorem profile_translation_remainder (u : Test) {R : ℝ} (hR : 0 ≤ R)
    (hu : tsupport (u : Space3 → ℝ) ⊆ ball 0 R) (h : Space3) (hh : ‖h‖ ≤ 1)
    (k n : ℕ) :
    SchwartzMap.seminorm ℝ k n (compSubConstCLM ℝ h u - u + lineDerivOp h u) ≤
      (R + 1) ^ k * SchwartzMap.seminorm ℝ 0 (n + 2) u * ‖h‖ ^ 2 := by
  let q := iteratedFDeriv ℝ n (⇑u)
  let C := SchwartzMap.seminorm ℝ 0 (n + 2) u
  have hC : 0 ≤ C := apply_nonneg _ _
  have hDiff : ContDiff ℝ n (fun w : Space3 => u (w - h)) :=
    (u.smooth n).comp (contDiff_id.sub contDiff_const)
  have hSub : ContDiff ℝ n ((fun w : Space3 => u (w - h)) - ⇑u) := hDiff.sub (u.smooth n)
  apply seminorm_le_bound ℝ k n _ (by positivity)
  intro z
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ n
    (((fun w : Space3 => u (w - h)) - ⇑u) + ⇑(lineDerivOp h u)) z‖ ≤ _
  rw [iteratedFDeriv_add_apply hSub.contDiffAt
    ((lineDerivOp h u).smooth n).contDiffAt,
    iteratedFDeriv_sub_apply hDiff.contDiffAt (u.smooth n).contDiffAt,
    iteratedFDeriv_comp_sub]
  by_cases hz : ‖z‖ ≤ R + 1
  · rw [profile_iteratedFDeriv_lineDeriv]
    change ‖z‖ ^ k * ‖q (z - h) - q z + fderiv ℝ q z h‖ ≤ _
    have hLip (x y : Space3) : ‖fderiv ℝ q y - fderiv ℝ q x‖ ≤ C * ‖y - x‖ := by
      dsimp only [q]
      rw [fderiv_iteratedFDeriv, Function.comp_apply, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
      refine (convex_univ : Convex ℝ (univ : Set Space3)).norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => (u.smooth ⊤).differentiable_iteratedFDeriv
          (mod_cast ENat.natCast_lt_top (n + 1)) w) (fun w _ => ?_)
        (mem_univ x) (mem_univ y)
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [pow_zero, one_mul] using u.le_seminorm ℝ 0 (n + 2) w
    have hRem : ‖q (z - h) - q z + fderiv ℝ q z h‖ ≤ C * ‖h‖ ^ 2 := by
      have hBound (w : Space3) (hw : w ∈ segment ℝ z (z - h)) :
          ‖fderiv ℝ q w - fderiv ℝ q z‖ ≤ C * ‖(z - h) - z‖ :=
        (hLip z w).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) hC)
      have hMean := (convex_segment z (z - h)).norm_image_sub_le_of_norm_fderiv_le'
        (fun w _ => (u.smooth ⊤).differentiable_iteratedFDeriv
          (mod_cast ENat.natCast_lt_top n) w) hBound
        (left_mem_segment ℝ z (z - h)) (right_mem_segment ℝ z (z - h))
      have hDelta : (z - h) - z = -h := by abel
      simpa only [hDelta, map_neg, norm_neg, sub_neg_eq_add, pow_two, mul_assoc] using hMean
    calc
      _ ≤ (R + 1) ^ k * (C * ‖h‖ ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hRem (norm_nonneg _) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · have hZero (v : Test) (hv : tsupport (v : Space3 → ℝ) ⊆ tsupport (u : Space3 → ℝ))
        (w : Space3) (hw : R ≤ ‖w‖) : iteratedFDeriv ℝ n (⇑v) w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro ht
      have hw' := hu (hv (tsupport_iteratedFDeriv_subset n ht))
      simp only [mem_ball, dist_zero_right] at hw'
      exact (not_lt_of_ge hw) hw'
    have hz₀ : R ≤ ‖z‖ := by linarith only [lt_of_not_ge hz]
    have hzh : R ≤ ‖z - h‖ := by
      have htri := norm_add_le (z - h) h
      rw [sub_add_cancel] at htri
      linarith only [lt_of_not_ge hz, htri, hh]
    rw [hZero u Subset.rfl _ hzh, hZero u Subset.rfl _ hz₀,
      hZero (lineDerivOp h u) (tsupport_lineDerivOp_subset h u) _ hz₀,
      sub_self, add_zero, norm_zero, mul_zero]
    positivity

/-- The derivative of translation by subtracting the shift is the negative
directional derivative in the topology of Schwartz seminorms. -/
theorem profile_translation (u : Test) (hu : HasCompactSupport (u : Space3 → ℝ)) (e : Space3) :
    Tendsto (fun t : ℝ => t⁻¹ • (compSubConstCLM ℝ (t • e) u - u))
      (𝓝[≠] 0) (𝓝 (-(lineDerivOp e u))) := by
  obtain ⟨R, hR, hSupport⟩ := hu.isBounded.subset_ball_lt 0 (0 : Space3)
  apply ((schwartz_withSeminorms ℝ Space3 ℝ).tendsto_nhds _ _).2
  rintro ⟨k, n⟩ ε hε
  let C := (R + 1) ^ k * SchwartzMap.seminorm ℝ 0 (n + 2) u * ‖e‖ ^ 2
  have hSmall : Tendsto (fun t : ℝ => C * ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C * ‖t‖) := by fun_prop
    simpa only [norm_zero, mul_zero] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hShift : Tendsto (fun t : ℝ => ‖t • e‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ‖t • e‖) := by fun_prop
    simpa only [zero_smul, norm_zero] using
      (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ),
    hSmall.eventually (Iio_mem_nhds hε), hShift.eventually (Iio_mem_nhds zero_lt_one)]
    with t ht hSmallt hShiftt
  have ht₀ : t ≠ 0 := ht
  have hEq :
      t⁻¹ • (compSubConstCLM ℝ (t • e) u - u) - -(lineDerivOp e u) =
        t⁻¹ • (compSubConstCLM ℝ (t • e) u - u + lineDerivOp (t • e) u) := by
    rw [sub_neg_eq_add, lineDerivOp_left_smul, smul_add, smul_smul, inv_mul_cancel₀ ht₀, one_smul]
  change SchwartzMap.seminorm ℝ k n (t⁻¹ • (compSubConstCLM ℝ (t • e) u - u) - -(lineDerivOp e u)) < ε
  rw [hEq, map_smul_eq_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left
    (profile_translation_remainder u hR.le hSupport (t • e) hShiftt.le k n)
    (inv_nonneg.mpr (norm_nonneg t))).trans_lt ?_
  change C * ‖t‖ < ε at hSmallt
  convert hSmallt using 1
  rw [norm_smul, mul_pow]
  field_simp [norm_ne_zero_iff.mpr ht₀]
  ring

/-- Taking a line derivative introduces no points of support. -/
theorem profile_translation_deriv_support (u : Test) (e : Space3) :
    tsupport (lineDerivOp e u : Test) ⊆ tsupport u :=
  tsupport_lineDerivOp_subset e u

end QG.Scalar.Measurements.Laboratory
