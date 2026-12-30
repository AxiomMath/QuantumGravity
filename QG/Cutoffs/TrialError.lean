import QG.Cutoffs.Operators

/-! Estimate the change of the true bottom and normalized ground from the action on one old
unit vector. No upper spectral cutoff or common operator domain is needed. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Cutoffs.Trial
open ScalarModel

variable {H : Hilbert} {g s : ℕ} {hbar κ Δ : ℝ}
    {A B : ScalarModel.Oscillator H hbar g s} {u x y : H.E}
    (h : Trial A u κ Δ) (ho : Oriented A.dyn u)
include h ho

theorem bottomError (hx : ‖x‖ = 1) (hn : ‖u - x‖ ≤ 1/2)
    (hg : Graph A.raw x y) (b : ℝ) :
    ‖A.bottom - b‖ ≤ 2 * ‖y - b • x‖ := by
  have hc : ‖A.dyn.S.vacuum - x‖ ≤ 1 := by
    rw [← dist_eq_norm]
    apply (dist_triangle _ u _).trans
    rw [dist_comm _ u,dist_eq_norm,dist_eq_norm]
    linarith [h.nearReference ho]
  have hl : 1/2 ≤ ‖⟪A.dyn.S.vacuum,x⟫_ℂ‖ := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [norm_sub_sq (𝕜 := ℂ),hx,vacuumNorm,RCLike.re_to_complex] at hs
    linarith [Complex.re_le_norm ⟪A.dyn.S.vacuum,x⟫_ℂ]
  linarith [mul_le_mul_of_nonneg_left hl (norm_nonneg (A.bottom-b)),bottomResidual A hg b]

/-- Subtract a positive multiple of the ground to make the
remainder perpendicular to the shared band vector. -/
theorem groundError (hx : ‖x‖ = 1) {a : ℝ} (ha : 0 ≤ a) (he : ⟪u,x⟫_ℂ = a)
    (hg : Graph A.dyn.energy.operator x y) :
    (7 * Δ / 8) * dist A.dyn.S.vacuum x ≤ 2 * ‖y‖ := by
  let v := A.dyn.S.vacuum
  let t := a / ‖groundProjection A.dyn u‖
  have ht : 0 ≤ t := div_nonneg ha (norm_nonneg _)
  have hp : ⟪u,x - t • v⟫_ℂ = 0 := by
    rw [inner_sub_right,← Complex.coe_smul,inner_smul_right,he,
      show ⟪u,v⟫_ℂ = (‖groundProjection A.dyn u‖ : ℂ) from h.phase ho,
      ← Complex.ofReal_mul,show t * ‖groundProjection A.dyn u‖ = a from
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h.projectionNe),sub_self]
  have hv : Graph A.dyn.energy.operator (x - t • v) y := by
    have hm := A.dyn.energy.operator.graph.sub_mem (Recognition.graphMem.mp hg)
      (Recognition.graphMem.mp (scaleGraph A.dyn.zero t))
    apply Recognition.graphMem.mpr
    simpa only [Prod.mk_sub_mk,smul_zero,sub_zero] using hm
  have hr : (7 * Δ / 8) * ‖x - t • v‖ ≤ ‖y‖ := by
    rcases (norm_nonneg (x - t • v)).eq_or_lt with hs|hs
    · rw [← hs,mul_zero]
      exact norm_nonneg _
    apply le_of_mul_le_mul_right _ hs
    have hl := h.shifted hv
    rw [hp,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,sq,← mul_assoc] at hl
    rw [mul_comm ‖y‖]
    exact hl.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hd : dist v x ≤ 2 * ‖x - t • v‖ := by
    have hb := abs_norm_sub_norm_le x (t • v)
    rw [hx,norm_smul_of_nonneg ht,show ‖v‖ = 1 from vacuumNorm _,mul_one] at hb
    apply (dist_triangle _ (t • v) _).trans
    rw [dist_comm _ x,dist_eq_norm,dist_eq_norm,
      show v - t • v = (1-t) • v from by rw [sub_smul,one_smul],
      norm_smul,show ‖v‖ = 1 from vacuumNorm _,Real.norm_eq_abs,mul_one,two_mul]
    exact add_le_add_left hb _
  have hΔ := h.gap
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 7 * Δ / 8 by positivity),hr]

/-- One action error controls both comparisons linearly in the
perturbation, with explicit dependence on the gap parameter. -/
theorem estimate (hx : ‖x‖ = 1) (hn : ‖u - x‖ ≤ 1/2)
    {a : ℝ} (ha : 0 ≤ a) (he : ⟪u,x⟫_ℂ = a) (hg : Graph A.raw x y) (b : ℝ) :
    ‖A.bottom - b‖ ≤ 2 * ‖y - b • x‖ ∧
      Δ * dist A.dyn.S.vacuum x ≤ 7 * ‖y - b • x‖ := by
  have hb := h.bottomError ho hx hn hg b
  have hs : Graph A.dyn.energy.operator x (y - A.bottom • x) :=
    (A.shifted _ _).mpr (by rw [sub_add_cancel]; exact hg)
  have hl := norm_sub_le_norm_sub_add_norm_sub y (b • x) (A.bottom • x)
  rw [← sub_smul,norm_smul,hx,mul_one,norm_sub_rev b] at hl
  exact ⟨hb,by linarith only [hb,hl,h.groundError ho hx ha he hs,norm_nonneg (y - b • x)]⟩

theorem changeOfLaw (hB : Trial B u κ Δ) (hoB : Oriented B.dyn u)
    (hg : Graph A.raw B.dyn.S.vacuum y) :
    let δ := ‖y - B.bottom • B.dyn.S.vacuum‖
    ‖A.bottom - B.bottom‖ ≤ 2 * δ ∧ Δ * dist A.dyn.S.vacuum B.dyn.S.vacuum ≤ 7 * δ ∧
      Δ * dist (groundProjection A.dyn) (groundProjection B.dyn) ≤ 14 * δ := by
  obtain ⟨hb,hv⟩ := h.estimate ho (vacuumNorm _) (hB.nearReference hoB)
    (norm_nonneg _) (hB.phase hoB) hg B.bottom
  have hp := mul_le_mul_of_nonneg_left (projectionDistance h.simple hB.simple) h.gap.le
  exact ⟨hb,hv,by linarith only [hv,hp]⟩

end QG.Cutoffs.Trial
