import QG.ScalarModel.WordArray
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-! Endpoint approximation by a scaled compact convex set. -/

noncomputable section

open Set QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- A supporting functional at the nearest point bounds the endpoint
error by the accumulated scalar allowance. -/
theorem flight_convex_step {Y : Hilbert} {W : Set Y.E} (hW : IsCompact W)
    (hc : Convex ℝ W) {t : ℝ} (ht : 0 ≤ t)
    {f p : ℝ → Y.E} {g q : ℝ → ℝ} (hg : g 0 = 0) (hgt : 0 ≤ g t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (p s) s)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt g (q s) s)
    (he : ∀ s ∈ Icc 0 t, ∃ y ∈ W, ‖p s - y‖ ≤ q s) :
    ∃ y ∈ W, ‖f t - f 0 - t • y‖ ≤ g t := by
  obtain ⟨z, hz, _⟩ := he 0 ⟨le_rfl, ht⟩
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact ⟨z, hz, by simpa only [sub_self, zero_smul, sub_zero, norm_zero] using hgt⟩
  let : InnerProductSpace ℝ Y.E := InnerProductSpace.rclikeToReal ℂ Y.E
  let u : Y.E := t⁻¹ • (f t - f 0)
  obtain ⟨y, hy, hMin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨z, hz⟩ hW.isComplete hc u
  let e : Y.E := f t - f 0 - t • y
  have heq : e = t • (u - y) := by
    simp only [e, u, smul_sub, smul_smul, mul_inv_cancel₀ ht'.ne', one_smul]
  have hSupport (v : Y.E) (hv : v ∈ W) : ⟪e, v - y⟫_ℝ ≤ 0 := by
    rw [heq, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos ht ((norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hMin v hv)
  let F (s : ℝ) := ⟪e, f s - f 0 - s • y⟫_ℝ - ‖e‖ * g s
  let F' (s : ℝ) := ⟪e, p s - y⟫_ℝ - ‖e‖ * q s
  have hDeriv (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt F (F' s) s := by
    have hLine : HasDerivAt (fun r : ℝ => r • y) y s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const y
    have hShift := ((hf s hs).sub_const (f 0)).fun_sub hLine
    have hInner := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s hShift
    exact hInner.fun_sub ((hd s hs).const_mul ‖e‖)
  have hRate (s : ℝ) (hs : s ∈ Icc 0 t) : F' s ≤ 0 := by
    obtain ⟨v, hv, hApprox⟩ := he s hs
    change ⟪e, p s - y⟫_ℝ - ‖e‖ * q s ≤ 0
    apply sub_nonpos.mpr
    rw [← sub_add_sub_cancel (p s) v y, inner_add_right]
    calc
      _ ≤ ‖e‖ * ‖p s - v‖ + 0 := add_le_add (real_inner_le_norm _ _) (hSupport v hv)
      _ ≤ _ := by
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left hApprox (norm_nonneg e)
  have hAnti : AntitoneOn F (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hDeriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => hRate s (interior_subset hs))
  have hEnd := hAnti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  change ⟪e, e⟫_ℝ - ‖e‖ * g t ≤ F 0 at hEnd
  have hZero : F 0 = 0 := by simp [F, hg]
  rw [hZero, real_inner_self_eq_norm_sq, pow_two, ← mul_sub] at hEnd
  refine ⟨y, hy, ?_⟩
  change ‖e‖ ≤ g t
  by_cases he₀ : e = 0
  · simpa only [he₀, norm_zero] using hgt
  · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hEnd (norm_pos_iff.mpr he₀))

end QG.Scalar.Fields
