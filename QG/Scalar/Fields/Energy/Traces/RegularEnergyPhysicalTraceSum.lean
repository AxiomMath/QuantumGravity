import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceContracted

/-! Sum the exterior quartets without truncating the white sum. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace QG.Scalar.Fields

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite probe sum and the complete white-basis series commute.
Quantitative derivatives add the individual quartet bounds. -/
theorem physicalTrace_sum_contracted {ι : Type*} [Fintype ι] (F : ι → H → ℝ)
    (C : ι → E → ℝ) (hF : ∀ a, ContDiff ℝ 2 (F a)) (hC : ∀ a, ContDiff ℝ 2 (C a))
    (U : E →L[ℝ] H →L[ℝ] H) (white : HilbertBasis ℕ ℝ H) (z : E) (w : H)
    (hSum : ∀ a, HasSum (fun n => (4 : ℝ)⁻¹ *
      (fderiv ℝ (fderiv ℝ (F a)) w (white n) (U z (white n)) +
        fderiv ℝ (fderiv ℝ (F a)) w (U z (white n)) (white n) +
        fderiv ℝ (fderiv ℝ (F a)) w (U z (white n)) (U z (white n)))) (C a z)) :
    let f (w : H) := ∑ a, F a w
    let c (z : E) := ∑ a, C a z
    ContDiff ℝ 2 f ∧ ContDiff ℝ 2 c ∧
    HasSum (fun n => (4 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ f) w (white n) (U z (white n)) +
      fderiv ℝ (fderiv ℝ f) w (U z (white n)) (white n) +
      fderiv ℝ (fderiv ℝ f) w (U z (white n)) (U z (white n)))) (c z) ∧
    ∀ m ≤ 2, ‖iteratedFDeriv ℝ m c z‖ ≤ ∑ a, ‖iteratedFDeriv ℝ m (C a) z‖ := by
  intro f c
  refine ⟨ContDiff.sum fun a _ => hF a, ContDiff.sum fun a _ => hC a, ?_, ?_⟩
  · have hD : fderiv ℝ f = fun x => ∑ a, fderiv ℝ (F a) x :=
      funext fun x => fderiv_fun_sum fun a _ => (hF a).differentiable (by decide) x
    have hD₂ : fderiv ℝ (fderiv ℝ f) w = ∑ a, fderiv ℝ (fderiv ℝ (F a)) w := by
      rw [hD, fderiv_fun_sum]
      exact fun a _ => ((hF a).fderiv_right (m := 1) (by decide)).differentiable (by decide) w
    simpa only [hD₂, sum_apply, ← Finset.sum_add_distrib, Finset.mul_sum] using
      (hasSum_sum fun a _ => hSum a)
  · intro m hm
    rw [iteratedFDeriv_fun_sum_apply (fun a _ => (hC a).contDiffAt.of_le (by exact_mod_cast hm))]
    exact norm_sum_le _ _

end QG.Scalar.Fields
