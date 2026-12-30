import QG.Approximation.Symbols.Mark
import QG.Approximation.Symbols.Assignments

/-! Normalize the matched term on the conservation plane. All ordered entries use the same positive mass, angular width and Gram multiplier. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {d a b g s : ℕ} {L δ ε : ℝ}

namespace Arrangement
variable (P : Arrangement a b (d+1))

def density (δ L : ℝ) : C(Window d L,ℝ) :=
  ⟨fun k => P.mark δ L (sample d L k) * P.mass δ (polygon k.val),
    ((P.mark δ L).continuous.comp (sample d L).continuous).mul
      ((P.mass_continuous δ).comp (polygon_continuous.comp continuous_subtype_val))⟩

theorem positive (hδ : 0 < δ) (hL : ‖fun i : Fin d => P.center i.succ‖ < L) :
    0 < ∫ k, P.density δ L k ∂windowMeasure d L := by
  refine window_positive _ (fun k => mul_nonneg (P.mark_nonneg δ _) (P.mass_nonneg δ _))
    (P.atCenter hL) hL ?_
  simp only [density,ContinuousMap.coe_mk,P.atCenter_polygon hL,P.mark_center hδ hL,
    P.mass_center,mul_one,hδ.ne',ne_eq,not_false_eq_true]

variable (D : Direction) (c : Constants) (A : ℕ) (z : Grid (d+1) g s)

theorem isolated (hz : marked z) {u : C(Box a b,ℝ)} (hu : P.represents D z u)
    (hε : 0 < ε) : Isolated D c (datum z u) ε A := by
  obtain ⟨G,hG⟩ := hz
  obtain ⟨δ,hδ,h⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (P.selection D c A z hu hε)).exists
  refine ⟨G,P.probe,P.additions z δ,P.additions_annular z δ,?_⟩
  filter_upwards [eventually_gt_atTop ‖fun i : Fin d => P.center i.succ‖] with L hL
  refine ⟨(P.constant c A z)⁻¹ • P.mark δ L,P.density δ L,P.positive hδ hL,?_⟩
  intro y θ k
  simp only [ContinuousMap.smul_apply,smul_eq_mul,density,ContinuousMap.coe_mk]
  by_cases h0 : P.mark δ L (sample d L k) = 0
  · simp [h0]
  have he := P.pointwise D c A z y G hG θ (polygon k.val)
    (fun σ => h σ y θ _ (P.mark_near k h0))
  rw [mul_comm (P.constant c A z)⁻¹,Complex.ofReal_mul,Complex.ofReal_inv,
    mul_assoc,mul_assoc (P.mark δ L _),Complex.ofReal_mul (P.mark δ L _),
    ← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.mark_nonneg _ _),
    mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left he (P.mark_nonneg ..)

end Arrangement
end QG.Approximation
