import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A fixed-cutoff Banach-space flow preserves the range of a bounded
projector once the actual vector field is tangent there. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Every local solution through a fixed point of a bounded projector
stays in its range when the field is tangent there in a neighborhood.
Local uniqueness applies to the original ambient field. -/
theorem eventuallyEq_projected_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (hP : ∀ x, P (P x) = P x) (F : E → E) (u : ℝ → E)
    (h₀ : P (u 0) = u 0) (hF : ContDiffAt ℝ 1 F (u 0))
    (hTangent : ∀ᶠ x in 𝓝 (u 0), P x = x → P (F x) = F x)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (F (u t)) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P (u t) = u t := by
  have hPF : ContDiffAt ℝ 1 (P ∘ F) (u 0) := P.contDiff.contDiffAt.comp (u 0) hF
  obtain ⟨w, hw₀, ε, hε, hω⟩ := hPF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add, Function.comp_apply] at hω
  have hD (t : ℝ) (ht : t ∈ Ioo (-ε) ε) : HasDerivAt (fun s => w s - P (w s)) 0 t := by
    have h := hω t ht
    exact (h.sub (P.hasFDerivAt.comp_hasDerivAt t h)).congr_deriv (by rw [hP, sub_self])
  have hFixed : ∀ t ∈ Ioo (-ε) ε, P (w t) = w t := by
    have hEq : EqOn (fun s => w s - P (w s)) (fun _ => (0 : E)) (Ioo (-ε) ε) := by
      apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      · exact fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
      · exact (differentiable_const (0 : E)).differentiableOn
      · intro t ht
        rw [(hD t ht).deriv, deriv_const]
      · exact ⟨neg_lt_zero.mpr hε, hε⟩
      · rw [hw₀, h₀, sub_self]
    exact fun t ht => (sub_eq_zero.mp (hEq ht)).symm
  have hAt : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hε) hε
  have hwCont : ContinuousAt w 0 := (hω 0 ⟨neg_lt_zero.mpr hε, hε⟩).continuousAt
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt w (F (w t)) t := by
    have hT : ∀ᶠ t in 𝓝 (0 : ℝ), P (w t) = w t → P (F (w t)) = F (w t) :=
      hwCont.eventually (hw₀.symm ▸ hTangent)
    filter_upwards [hAt, hT] with t ht hh
    exact (hω t ht).congr_deriv (hh (hFixed t ht))
  obtain ⟨K, S, hS, hLip⟩ := hF.exists_lipschitzOnWith
  have huS : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ S :=
    (Filter.Eventually.self_of_nhds hu).continuousAt.eventually hS
  have hwS : ∀ᶠ t in 𝓝 (0 : ℝ), w t ∈ S := hwCont.eventually (hw₀.symm ▸ hS)
  have hEq : u =ᶠ[𝓝 (0 : ℝ)] w := ODE_solution_unique_of_eventually
    (v := fun _ x => F x) (s := fun _ => S) (Eventually.of_forall fun _ => hLip)
    (hu.and huS) (hw.and hwS) hw₀.symm
  filter_upwards [hEq, hAt] with t h ht
  rw [h]
  exact hFixed t ht

end QG.Scalar.Geometry.AuxiliaryPrice
