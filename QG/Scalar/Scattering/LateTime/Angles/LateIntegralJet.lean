import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic

/-! First jets of parameter integrals with a common integrable majorant. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

private theorem late_integral_fderiv_measurable
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → α → ℂ} (hm : ∀ y, AEStronglyMeasurable (F y) ν) {y : E}
    (hd : ∀ᵐ q ∂ν, DifferentiableAt ℝ (fun x => F x q) y) :
    AEStronglyMeasurable (fun q => fderiv ℝ (fun x => F x q) y) ν := by
  classical
  let D (q : α) := fderiv ℝ (fun x => F x q) y
  have hDirection (v : E) : AEStronglyMeasurable (fun q => D q v) ν := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun r q => r⁻¹ • (F (y + r • v) q - F y q)) ?_ ?_
    · intro r
      exact ((hm (y + r • v)).sub (hm y)).const_smul r⁻¹
    · filter_upwards [hd] with q hq
      have hp : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
      have hLine : HasDerivAt (fun r : ℝ => F (y + r • v) q) (D q v) 0 :=
        hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
      simpa only [zero_add, zero_smul, add_zero] using hLine.tendsto_slope_zero
  let b := Module.finBasis ℝ E
  let coord (i : Fin (Module.finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  have hExpand (q : α) : D q = ∑ i, (coord i).smulRight (D q (b i)) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, coord,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    simp_rw [← map_smul]
    rw [← map_sum, b.sum_repr]
  change AEStronglyMeasurable D ν
  rw [show D = fun q => ∑ i, (coord i).smulRight (D q (b i)) from funext hExpand]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E ℂ (coord i)).continuous.comp_aestronglyMeasurable
      (hDirection (b i))

/-- Integrate a fibrewise continuously differentiable family over a fixed measure.
An integrable majorant on values and Fréchet derivatives provides the two
corresponding bounds on the integral. -/
theorem late_integral_jet {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → α → ℂ} {g : α → ℝ} (hg : Integrable g ν)
    (hm : ∀ y, AEStronglyMeasurable (F y) ν)
    (h : ∀ᵐ q ∂ν, ContDiff ℝ 1 (fun y => F y q) ∧
      ∀ y, ‖F y q‖ ≤ g q ∧ ‖fderiv ℝ (fun x => F x q) y‖ ≤ g q) :
    ContDiff ℝ 1 (fun y => ∫ q, F y q ∂ν) ∧
      ∀ y, ‖∫ q, F y q ∂ν‖ ≤ ∫ q, g q ∂ν ∧
        ‖fderiv ℝ (fun x => ∫ q, F x q ∂ν) y‖ ≤ ∫ q, g q ∂ν := by
  let D (y : E) (q : α) := fderiv ℝ (fun x => F x q) y
  have hFbound (y : E) : ∀ᵐ q ∂ν, ‖F y q‖ ≤ g q :=
    h.mono fun _ hq => (hq.2 y).1
  have hDbound : ∀ᵐ q ∂ν, ∀ y, ‖D y q‖ ≤ g q :=
    h.mono fun _ hq y => (hq.2 y).2
  have hFdiff : ∀ᵐ q ∂ν, Differentiable ℝ (fun x => F x q) :=
    h.mono fun _ hq => hq.1.differentiable_one
  have hDmeas (y : E) : AEStronglyMeasurable (D y) ν :=
    late_integral_fderiv_measurable hm (hFdiff.mono fun _ hq => hq y)
  have hIntegralDiff (y : E) :
      HasFDerivAt (fun x => ∫ q, F x q ∂ν) (∫ q, D y q ∂ν) y := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
      (F' := D) univ_mem (.of_forall hm) (hg.mono' (hm y) (hFbound y))
      (hDmeas y) (hDbound.mono fun _ hq x _ => hq x) hg ?_
    exact hFdiff.mono fun _ hq x _ => (hq x).hasFDerivAt
  have hcD : Continuous (fun y => ∫ q, D y q ∂ν) :=
    continuous_of_dominated hDmeas (fun y => hDbound.mono fun _ hq => hq y) hg
      (h.mono fun _ hq => (contDiff_one_iff_fderiv.mp hq.1).2)
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hcD, hIntegralDiff⟩, fun y => ?_⟩
  refine ⟨norm_integral_le_of_norm_le hg (hFbound y), ?_⟩
  rw [(hIntegralDiff y).fderiv]
  exact norm_integral_le_of_norm_le hg (hDbound.mono fun _ hq => hq y)

/-- The first-jet integral estimate on a real parameter line. -/
theorem late_integral_line {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℝ → α → ℂ} {g : α → ℝ} (hg : Integrable g ν)
    (hm : ∀ y, AEStronglyMeasurable (F y) ν)
    (h : ∀ᵐ q ∂ν, ContDiff ℝ 1 (fun y => F y q) ∧
      ∀ y, ‖F y q‖ ≤ g q ∧ ‖deriv (fun x => F x q) y‖ ≤ g q) :
    ContDiff ℝ 1 (fun y => ∫ q, F y q ∂ν) ∧
      ∀ y, ‖∫ q, F y q ∂ν‖ ≤ ∫ q, g q ∂ν ∧
        ‖deriv (fun x => ∫ q, F x q ∂ν) y‖ ≤ ∫ q, g q ∂ν := by
  simp only [norm_deriv_eq_norm_fderiv] at h ⊢
  exact late_integral_jet hg hm h

end QG.Scalar.Scattering
