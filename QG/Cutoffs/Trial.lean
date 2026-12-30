import QG.Cutoffs.Degree
import QG.Recognition.Energy

/-! Volume I, `sp:I:ct:trial`. The floor uses the fixed band reference throughout the wall
variation. The cap may be attained at infinity. -/

noncomputable section
open Filter NormedSpace
open scoped InnerProductSpace Topology ComplexConjugate
namespace QG.Cutoffs
open ScalarModel

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ}

theorem vacuumNorm (D : Dynamics H hbar) : ‖D.S.vacuum‖ = 1 := by
  have h := congrArg Complex.re D.S.normalized
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at h
  nlinarith [norm_nonneg D.S.vacuum]

theorem lineProjection {D : Dynamics H hbar} (hs : D.simple) (v : H.E) :
    groundProjection D v = ⟪D.S.vacuum, v⟫_ℂ • D.S.vacuum := by
  obtain ⟨z, hz⟩ := hs _ (projectGround D v)
  have h := projectOrthogonal D v _ D.zero
  rw [hz, inner_sub_left, inner_smul_left, D.S.normalized, mul_one, sub_eq_zero] at h
  rw [hz, ← inner_conj_symm, h, starRingEnd_self_apply]

/-- Only fixes a phase when the projection is nonzero. -/
def Oriented (D : Dynamics H hbar) (u : H.E) : Prop :=
  groundProjection D u ≠ 0 → D.S.vacuum = normalize (groundProjection D u)

/-- Consequences of the strict trial and nonradial floor on the raw operator.
The cap and the floor can pass to a limit without any slack. -/
structure Trial (A : ScalarModel.Oscillator H hbar g s) (u : H.E) (κ Δ : ℝ) : Prop where
  gap : 0 < Δ
  unit : ‖u‖ = 1
  trial : ∃ w, Graph A.raw u w ∧ (⟪u,w⟫_ℂ).re ≤ κ + Δ / 8
  floor : ∀ v w, Graph A.raw v w →
    κ * ‖v‖ ^ 2 + Δ * (‖v‖ ^ 2 - ‖⟪u,v⟫_ℂ‖ ^ 2) ≤ (⟪v,w⟫_ℂ).re

namespace Trial
variable {A : ScalarModel.Oscillator H hbar g s} {u : H.E} {κ Δ : ℝ} (h : Trial A u κ Δ)
include h

theorem cap : A.bottom ≤ κ + Δ / 8 := by
  obtain ⟨_, ⟨hm, rfl⟩, he⟩ := h.trial
  have hl := A.lower ⟨u, hm⟩
  simp only [h.unit, one_pow, mul_one] at hl
  exact hl.trans he

theorem shifted {v w : H.E} (hv : Graph A.dyn.energy.operator v w) :
    (7 * Δ / 8) * ‖v‖ ^ 2 - Δ * ‖⟪u,v⟫_ℂ‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re := by
  have hf := h.floor _ _ ((A.shifted _ _).mp hv)
  rw [inner_add_right, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at hf
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hf
  linarith [mul_le_mul_of_nonneg_right h.cap (sq_nonneg ‖v‖)]

theorem overlap : 7 / 8 ≤ ‖⟪u,A.dyn.S.vacuum⟫_ℂ‖ ^ 2 := by
  have hf := h.shifted A.dyn.zero
  rw [vacuumNorm, inner_zero_right, Complex.zero_re] at hf
  apply le_of_mul_le_mul_left _ h.gap
  linarith

theorem ne : ⟪u,A.dyn.S.vacuum⟫_ℂ ≠ 0 := by
  intro hz
  have hl := h.overlap
  rw [hz, norm_zero] at hl
  norm_num at hl

/-- Subtract the multiple perpendicularizing against u. The true shifted
energy is unchanged because A's stored vacuum solves its exact zero graph. -/
theorem residual {v w : H.E} (hv : Graph A.dyn.energy.operator v w) :
    (7 * Δ / 8) * ‖v - (⟪u,v⟫_ℂ / ⟪u,A.dyn.S.vacuum⟫_ℂ) • A.dyn.S.vacuum‖ ^ 2 ≤
      (⟪v,w⟫_ℂ).re := by
  let z := ⟪u,v⟫_ℂ / ⟪u,A.dyn.S.vacuum⟫_ℂ
  have hg : Graph A.dyn.energy.operator (v - z • A.dyn.S.vacuum) w := by
    have hg := A.dyn.energy.operator.graph.sub_mem (Recognition.graphMem.mp hv)
      (A.dyn.energy.operator.graph.smul_mem z (Recognition.graphMem.mp A.dyn.zero))
    apply Recognition.graphMem.mpr
    simpa only [Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero] using hg
  have he : ⟪A.dyn.S.vacuum,w⟫_ℂ = 0 := by
    obtain ⟨ho, hoe⟩ := A.dyn.zero
    obtain ⟨hm, hme⟩ := hv
    have hs := Recognition.realSymmetric A.dyn.energy measurable_id ⟨_,ho⟩ ⟨_,hm⟩
    change ⟪A.dyn.energy.operator ⟨_,ho⟩,v⟫_ℂ =
      ⟪A.dyn.S.vacuum,A.dyn.energy.operator ⟨_,hm⟩⟫_ℂ at hs
    rw [hoe, hme, inner_zero_left] at hs
    exact hs.symm
  have hl := h.shifted hg
  rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ h.ne, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, inner_sub_left, inner_smul_left,
    he, mul_zero, sub_zero] at hl
  exact hl

theorem simple : A.dyn.simple := by
  intro v hv
  have hr := h.residual hv
  rw [inner_zero_right, Complex.zero_re] at hr
  have hΔ := h.gap
  refine ⟨⟪u,v⟫_ℂ / ⟪u,A.dyn.S.vacuum⟫_ℂ, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hr (by positivity))
    (sq_nonneg _))

theorem separated {v w : H.E} (hv : Graph A.dyn.energy.operator v w)
    (ho : ⟪v,A.dyn.S.vacuum⟫_ℂ = 0) :
    (7 * Δ / 8) * ‖v‖ ^ 2 ≤ (⟪v,w⟫_ℂ).re := by
  apply le_trans _ (h.residual hv)
  have hΔ := h.gap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ho, mul_zero, map_zero, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem projectionBound : 7 / 8 ≤ ‖groundProjection A.dyn u‖ ^ 2 := by
  rw [lineProjection h.simple, norm_smul, vacuumNorm, mul_one, norm_inner_symm]
  exact h.overlap

theorem projectionNe : groundProjection A.dyn u ≠ 0 := by
  intro he
  have hb := h.projectionBound
  rw [he] at hb
  norm_num at hb

theorem phase (hphase : Oriented A.dyn u) :
    ⟪u,A.dyn.S.vacuum⟫_ℂ = (‖groundProjection A.dyn u‖ : ℂ) := by
  rw [hphase h.projectionNe]
  exact (normalizedGround A h.projectionNe).2.2

theorem nearReference (hphase : Oriented A.dyn u) : ‖u - A.dyn.S.vacuum‖ ≤ 1 / 2 := by
  have hlow : 7 / 8 ≤ ‖groundProjection A.dyn u‖ := by
    nlinarith [h.projectionBound, norm_nonneg (groundProjection A.dyn u)]
  have he := norm_sub_sq (𝕜 := ℂ) u A.dyn.S.vacuum
  rw [h.phase hphase, RCLike.re_to_complex, Complex.ofReal_re, h.unit, vacuumNorm] at he
  nlinarith

end Trial
end QG.Cutoffs
