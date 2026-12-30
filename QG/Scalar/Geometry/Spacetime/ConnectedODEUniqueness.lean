import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Connected.Clopen

/-! Propagation of local ODE uniqueness along a connected parameter set. -/

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry

/-- A vector field need only be locally Lipschitz where two trajectories meet.
Local uniqueness propagates equality along the preconnected parameter set. -/
theorem ode_eqOn_of_preconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {f g : ℝ → E} {I : Set ℝ} (hI : IsPreconnected I)
    (hf : ∀ s ∈ I, ∀ᶠ t in 𝓝 s, HasDerivAt f (v (f t)) t)
    (hg : ∀ s ∈ I, ∀ᶠ t in 𝓝 s, HasDerivAt g (v (g t)) t)
    (hv : ∀ t ∈ I, f t = g t → ContDiffAt ℝ 1 v (f t))
    {s : ℝ} (hs : s ∈ I) (he : f s = g s) : EqOn f g I := by
  let S : Set I := {t | f t = g t}
  have hfc (t : ℝ) (ht : t ∈ I) : ContinuousAt f t := (hf t ht).self_of_nhds.continuousAt
  have hgc (t : ℝ) (ht : t ∈ I) : ContinuousAt g t := (hg t ht).self_of_nhds.continuousAt
  have hc : IsClosed S := isClosed_eq
    (continuousOn_iff_continuous_domRestrict.mp (fun t ht => (hfc t ht).continuousWithinAt))
    (continuousOn_iff_continuous_domRestrict.mp (fun t ht => (hgc t ht).continuousWithinAt))
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hEq : f t = g t := ht
    obtain ⟨K,U,hU,hLip⟩ := ((hv t t.property hEq).hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith
    have hF := (hfc t t.property).tendsto.eventually hU
    have hG := (hgc t t.property).tendsto.eventually (hEq ▸ hU)
    have h := ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => U)
      (Eventually.of_forall fun _ => hLip) ((hf t t.property).and hF) ((hg t t.property).and hG) hEq
    exact continuous_subtype_val.continuousAt.tendsto.eventually h
  have hPre : IsPreconnected (univ : Set I) :=
    preconnectedSpace_iff_univ.mp (isPreconnected_iff_preconnectedSpace.mp hI)
  have hall := hPre.subset_isClopen ⟨hc,ho⟩ ⟨⟨s,hs⟩,mem_univ _,he⟩
  exact fun t ht => hall (show (⟨t,ht⟩ : I) ∈ univ from mem_univ _)

end QG.Scalar.Geometry
