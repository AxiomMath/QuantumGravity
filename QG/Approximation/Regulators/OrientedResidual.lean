import QG.Oscillator.Finite
import QG.Spectral.Core

/-! The trial vector fixes a real positive overlap on both lines. Subtracting the scalar matching that overlap improves the energy residual estimate to first order. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s : ℕ} {hbar κ Δ : ℝ}
    {A : ScalarModel.Oscillator H hbar g s} {r v y : H.E}

theorem oriented_residual (h : Cutoffs.Trial A r κ Δ) (ha : Cutoffs.Oriented A.dyn r)
    (hv : ‖v‖ = 1) (hp : ∃ a : ℝ, 0 ≤ a ∧ ⟪r,v⟫_ℂ = (a:ℂ))
    (hg : Graph A.dyn.energy.operator v y) :
    ‖v - A.dyn.S.vacuum‖ ≤ (2 / (7*Δ/8)) * ‖y‖ := by
  obtain ⟨a,ha',he⟩ := hp
  let t := a / ‖Cutoffs.groundProjection A.dyn r‖
  let u := A.dyn.S.vacuum
  have hu : ‖u‖ = 1 := Cutoffs.vacuumNorm _
  have ht : 0 ≤ t := div_nonneg ha' (norm_nonneg _)
  have ho : ⟪r,v-t • u⟫_ℂ = 0 := by
    rw [inner_sub_right,← Complex.coe_smul,inner_smul_right,he]
    unfold u t
    rw [h.phase ha,← Complex.ofReal_mul]
    rw [div_mul_cancel₀ a (norm_ne_zero_iff.mpr h.projectionNe),sub_self]
  have hh : Graph A.dyn.energy.operator (v-t • u) y := by
    simpa only [smul_zero,sub_zero] using graphSub hg (Cutoffs.scaleGraph A.dyn.zero t)
  have hlo : 0 < 7*Δ/8 := by have := h.gap; positivity
  have hb : ‖v-t • u‖ ≤ ‖y‖ / (7*Δ/8) := by
    have hf := h.shifted hh
    rw [ho,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,pow_two,← mul_assoc] at hf
    have hmul := hf.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    rcases (norm_nonneg (v-t • u)).eq_or_lt with hz|hz
    · rw [← hz]; positivity
    rw [le_div_iff₀' hlo]
    exact le_of_mul_le_mul_right (hmul.trans_eq (mul_comm _ _)) hz
  have hnear : ‖t • u-u‖ ≤ ‖v-t • u‖ := by
    have ht' := abs_norm_sub_norm_le (t • u) v
    rw [norm_smul,hu,hv,mul_one,Real.norm_of_nonneg ht,norm_sub_rev] at ht'
    rw [show t • u-u = (t-1) • u by rw [sub_smul,one_smul],norm_smul,hu,mul_one,Real.norm_eq_abs]
    exact ht'
  exact (norm_sub_le_norm_sub_add_norm_sub v (t • u) u).trans
    ((add_le_add hb (hnear.trans hb)).trans_eq (by ring))

end QG.Approximation
