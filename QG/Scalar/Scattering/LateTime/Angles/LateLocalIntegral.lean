import QG.Scalar.Scattering.LateTime.Angles.LateIntegralJet

/-! Differentiation of a fixed-measure integral under local domination. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open private late_integral_fderiv_measurable from QG.Scalar.Scattering.LateTime.Angles.LateIntegralJet

/-- An integrable majorant on a neighborhood bounds both the value and the first
Fréchet derivative of the integral at its center. -/
theorem late_local_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → α → ℂ} {g : α → ℝ} {V : Set E} {y : E}
    (hV : V ∈ 𝓝 y) (hg : Integrable g ν) (hm : ∀ x, AEStronglyMeasurable (F x) ν)
    (h : ∀ᵐ q ∂ν, ∀ x ∈ V, ContDiffAt ℝ 1 (fun z => F z q) x ∧
      ‖F x q‖ ≤ g q ∧ ‖fderiv ℝ (fun z => F z q) x‖ ≤ g q) :
    ContDiffAt ℝ 1 (fun x => ∫ q, F x q ∂ν) y ∧
      ‖∫ q, F y q ∂ν‖ ≤ ∫ q, g q ∂ν ∧
      ‖fderiv ℝ (fun x => ∫ q, F x q ∂ν) y‖ ≤ ∫ q, g q ∂ν := by
  let U := interior V
  let D (x : E) (q : α) := fderiv ℝ (fun z => F z q) x
  have hU : U ∈ 𝓝 y := interior_mem_nhds.mpr hV
  have hy : y ∈ U := mem_of_mem_nhds hU
  have hFbound (x : E) (hx : x ∈ U) : ∀ᵐ q ∂ν, ‖F x q‖ ≤ g q :=
    h.mono fun _ hq => (hq x (interior_subset hx)).2.1
  have hDbound : ∀ᵐ q ∂ν, ∀ x ∈ U, ‖D x q‖ ≤ g q :=
    h.mono fun _ hq x hx => (hq x (interior_subset hx)).2.2
  have hFdiff : ∀ᵐ q ∂ν, ∀ x ∈ U, DifferentiableAt ℝ (fun z => F z q) x :=
    h.mono fun _ hq x hx => (hq x (interior_subset hx)).1.differentiableAt one_ne_zero
  have hDmeas (x : E) (hx : x ∈ U) : AEStronglyMeasurable (D x) ν :=
    late_integral_fderiv_measurable hm (hFdiff.mono fun _ hq => hq x hx)
  have hIntegralDiff (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun z => ∫ q, F z q ∂ν) (∫ q, D x q ∂ν) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D)
      (isOpen_interior.mem_nhds hx) (.of_forall hm) (hg.mono' (hm x) (hFbound x hx))
      (hDmeas x hx) hDbound hg ?_
    exact hFdiff.mono fun _ hq z hz => (hq z hz).hasFDerivAt
  have hcD : ContinuousOn (fun x => ∫ q, D x q ∂ν) U := by
    refine continuousOn_of_dominated hDmeas (fun x hx => hDbound.mono fun _ hq => hq x hx) hg ?_
    exact h.mono fun _ hq x hx =>
      ((hq x (interior_subset hx)).1.continuousAt_fderiv one_ne_zero).continuousWithinAt
  refine ⟨contDiffAt_one_iff.mpr ⟨_, U, hU, hcD, hIntegralDiff⟩,
    norm_integral_le_of_norm_le hg (hFbound y hy), ?_⟩
  rw [(hIntegralDiff y hy).fderiv]
  exact norm_integral_le_of_norm_le hg (hDbound.mono fun _ hq => hq y hy)

end QG.Scalar.Scattering
