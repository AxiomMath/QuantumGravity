import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-! Two-date first-order expansion for the free translates of a radial flow. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialGroup

open private rareReturn_flow_derivative_at rareReturn_flow_displacement_le
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c}

private theorem fastFlow_move (F : Flow x) (r : ℝ) (v u : x.H.E) :
    ⟪F.run r v, u⟫_ℂ = ⟪v, F.run (-r) u⟫_ℂ := by
  rw [← (F.run r).inner_map_map v (F.run (-r) u), ← F.group, add_neg_cancel, F.zero]

private theorem fastFlow_signed_entry (F : Flow x) {u v y z : x.H.E}
    (hy : HasDerivAt (fun r => F.run r u) y 0) (hz : HasDerivAt (fun r => F.run r v) z 0)
    (b : ℝ) (hb : |b| ≤ 1) :
    ‖⟪v, F.run b u⟫_ℂ - ⟪v, u⟫_ℂ - (b : ℂ) * ⟪v, y⟫_ℂ‖ ≤ ‖y‖ * ‖z‖ := by
  let g (r : ℝ) := ⟪v, F.run r u⟫_ℂ - ⟪v, u⟫_ℂ - (r : ℂ) * ⟪v, y⟫_ℂ
  have hDeriv (r : ℝ) : HasDerivAt g ⟪F.run (-r) v - v, y⟫_ℂ r := by
    have hMove : ⟪F.run (-r) v, y⟫_ℂ = ⟪v, F.run r y⟫_ℂ := by
      simpa only [neg_neg] using fastFlow_move F (-r) v y
    have hInner := (hasDerivAt_const r v).inner ℂ (rareReturn_flow_derivative_at F hy r)
    have hLinear := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const ⟪v, y⟫_ℂ
    rw [inner_sub_left, hMove]
    change HasDerivAt ((fun q : ℝ => ⟪v, F.run q u⟫_ℂ - ⟪v, u⟫_ℂ) -
      fun q : ℝ => (q : ℂ) * ⟪v, y⟫_ℂ) _ r
    simpa only [inner_zero_left, add_zero, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (hInner.sub_const ⟪v, u⟫_ℂ).sub hLinear
  have hDerivativeBound (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) : ‖deriv g r‖ ≤ ‖y‖ * ‖z‖ := by
    rw [(hDeriv r).deriv]
    have hDisp : ‖F.run (-r) v - v‖ ≤ ‖z‖ := by
      apply (rareReturn_flow_displacement_le F hz (-r)).trans
      rw [abs_neg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_le.mpr hr) (norm_nonneg z)
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hDisp (norm_nonneg y)).trans_eq (mul_comm _ _))
  have hMean := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun r _ => (hDeriv r).differentiableAt) hDerivativeBound
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) (abs_le.mp hb)
  have hg₀ : g 0 = 0 := by
    simp only [g, F.zero, sub_self, Complex.ofReal_zero, zero_mul]
  have hRem : ‖g b‖ ≤ ‖y‖ * ‖z‖ * |b| := by
    simpa only [hg₀, sub_zero, Real.norm_eq_abs] using hMean
  exact hRem.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb)

/-- The free translate of the flow at parameter one moves a vector by at
most the norm of its derivative at the corresponding free date. -/
theorem fastFlow_displacement (F : Flow x) (t : ℝ) (u : x.H.E) {y : x.H.E}
    (hy : HasDerivAt (fun r => F.run r (x.F.free t u)) y 0) :
    ‖delayFreeConjugate x (unitaryOp (F.run 1)) t u - u‖ ≤ ‖y‖ := by
  rw [← free_norm t (delayFreeConjugate x (unitaryOp (F.run 1)) t u - u),
    map_sub, delayFreeConjugate_apply, delay_free_cancel]
  change ‖F.run 1 (x.F.free t u) - x.F.free t u‖ ≤ ‖y‖
  simpa only [abs_one, one_mul] using rareReturn_flow_displacement_le F hy 1

/-- The two translated unitary columns have the signed difference of their
first-order entries, with one single-date remainder at each end and one
product of displacements across the two dates. -/
theorem fastFlow_two_end (F : Flow x) (t s : ℝ) (u v : x.H.E) {y z y' z' : x.H.E}
    (hy : HasDerivAt (fun r => F.run r (x.F.free t u)) y 0)
    (hz : HasDerivAt (fun r => F.run r (x.F.free t v)) z 0)
    (hy' : HasDerivAt (fun r => F.run r (x.F.free s u)) y' 0)
    (hz' : HasDerivAt (fun r => F.run r (x.F.free s v)) z' 0) :
    let R := delayFreeConjugate x (unitaryOp (F.run 1))
    ‖⟪R s v, R t u⟫_ℂ - ⟪v, u⟫_ℂ -
      (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, y'⟫_ℂ)‖ ≤
      ‖y‖ * ‖z‖ + ‖y'‖ * ‖z'‖ + ‖y‖ * ‖z'‖ := by
  intro R
  have hFree (a : ℝ) : ⟪x.F.free a v, x.F.free a u⟫_ℂ = ⟪v, u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, delay_free_adjoint]
    have hCancel : x.F.free (-a) (x.F.free a u) = u := by
      simpa only [neg_neg] using delay_free_cancel x (-a) u
    rw [hCancel]
  have hRight : ⟪v, R t u⟫_ℂ = ⟪x.F.free t v, F.run 1 (x.F.free t u)⟫_ℂ := by
    simp only [R, delayFreeConjugate_apply, ← delay_free_adjoint t,
      ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hLeft : ⟪R s v, u⟫_ℂ = ⟪x.F.free s v, F.run (-1) (x.F.free s u)⟫_ℂ := by
    simp only [R, delayFreeConjugate_apply, ← delay_free_adjoint s,
      ContinuousLinearMap.adjoint_inner_left]
    exact fastFlow_move F 1 (x.F.free s v) (x.F.free s u)
  have hT : ‖⟪v, R t u - u⟫_ℂ - ⟪x.F.free t v, y⟫_ℂ‖ ≤ ‖y‖ * ‖z‖ := by
    rw [inner_sub_right, hRight, ← hFree t]
    simpa only [Complex.ofReal_one, one_mul] using fastFlow_signed_entry F hy hz 1 (by norm_num)
  have hS : ‖⟪R s v - v, u⟫_ℂ + ⟪x.F.free s v, y'⟫_ℂ‖ ≤ ‖y'‖ * ‖z'‖ := by
    rw [inner_sub_left, hLeft, ← hFree s]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, sub_neg_eq_add] using
      fastFlow_signed_entry F hy' hz' (-1) (by norm_num)
  have hMixed : ‖⟪R s v - v, R t u - u⟫_ℂ‖ ≤ ‖y‖ * ‖z'‖ :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul (fastFlow_displacement F s v hz') (fastFlow_displacement F t u hy)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hExpand : ⟪R s v, R t u⟫_ℂ - ⟪v, u⟫_ℂ -
      (⟪x.F.free t v, y⟫_ℂ - ⟪x.F.free s v, y'⟫_ℂ) =
      (⟪v, R t u - u⟫_ℂ - ⟪x.F.free t v, y⟫_ℂ) +
        (⟪R s v - v, u⟫_ℂ + ⟪x.F.free s v, y'⟫_ℂ) + ⟪R s v - v, R t u - u⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right]
    abel
  rw [hExpand]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hT hS)) hMixed)

end QG.Scalar.Scattering
