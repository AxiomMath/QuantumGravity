import QG.Geometry.Constraints.Decay

/-! First variation at any small base point, along arbitrary real
curves differentiable at the origin. The neighborhood does not depend
on the direction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {f : E → Function3}

theorem Decay.pointwise (hf : Decay d f) :
    ∀ᶠ y in 𝓝 0, ∀ x, DifferentiableAt ℝ (fun w => f w x) y := by
  obtain ⟨F, ha, he⟩ := hf
  filter_upwards [ha.eventually_analyticAt, he.eventually_nhds] with y hy h x
  let L := weight d x • BoundedContinuousFunction.evalCLM (β := ℝ) ℝ x
  exact ((L.differentiableAt).comp y hy.differentiableAt).congr_of_eventuallyEq
    (h.mono fun _ hw => hw x)

theorem Decay.under_integral (hf : Decay d f) (hd : 12 < d) :
    ∀ᶠ y in 𝓝 0, ∀ a : ℝ → E, a 0 = y → DifferentiableAt ℝ a 0 →
      ∀ g : Function3, (∀ x, HasDerivAt (fun t => f (a t) x) (g x) 0) →
        Integrable g ∧ HasDerivAt (fun t => ∫ x, f (a t) x) (∫ x, g x) 0 := by
  obtain ⟨F, ha, he⟩ := hf
  have hw := weight_integrable hd
  filter_upwards [ha.eventually_analyticAt, he.eventually_nhds] with y hy h a h0 had g hg
  subst y
  have he' := had.continuousAt.tendsto.eventually h
  have hD := (hy.differentiableAt.comp 0 had).hasDerivAt
  let D := deriv (F ∘ a) 0
  have hG : g = fun x => weight d x * D x := by
    funext x
    let L := weight d x • BoundedContinuousFunction.evalCLM (β := ℝ) ℝ x
    refine (hg x).unique ((L.hasFDerivAt.comp_hasDerivAt 0 hD).congr_of_eventuallyEq ?_)
    exact he'.mono fun _ ht => ht x
  rw [hG]
  refine ⟨integrable_bounded hw _, ((testIntegral hw).hasFDerivAt.comp_hasDerivAt 0 hD)
    |>.congr_of_eventuallyEq ?_⟩
  filter_upwards [he'] with t ht
  rw [funext ht]
  rfl

end QG.Geometry
