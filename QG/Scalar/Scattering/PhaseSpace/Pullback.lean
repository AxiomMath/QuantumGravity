import QG.Scalar.Scattering.PhaseSpace.Charts

/-! Change of variables on a conservation chart, including compact support
and the value of the transformed density at the chart centre. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def chartDensity (e : OpenPartialHomeomorph E E) (g : E → ℝ) : E → ℝ :=
  e.source.indicator (fun y => |(fderiv ℝ e y).det| * g (e y))

theorem chartDensity_regular (e : OpenPartialHomeomorph E E)
    (he : ∀ y ∈ e.source, ContDiffAt ℝ 1 e y)
    (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (ht : tsupport g ⊆ e.target) :
    Continuous (chartDensity e g) ∧ HasCompactSupport (chartDensity e g) := by
  have hk : IsCompact (e.symm '' tsupport g) :=
    hs.image_of_continuousOn (e.continuousOn_symm.mono ht)
  have hm : Function.support (chartDensity e g) ⊆ e.symm '' tsupport g := by
    intro y hy
    by_cases h : y ∈ e.source
    · refine ⟨e y, subset_tsupport g ?_, e.left_inv h⟩
      intro hz
      exact hy (by simp [chartDensity, h, hz])
    exact (hy (indicator_of_notMem h _)).elim
  refine ⟨continuous_iff_continuousAt.mpr fun y => ?_,
    hk.of_isClosed_subset isClosed_closure (closure_minimal hm hk.isClosed)⟩
  by_cases h : y ∈ e.source
  · have hd : ContinuousAt (fun t => (fderiv ℝ e t).det) y :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((he y h).continuousAt_fderiv one_ne_zero)
    apply (hd.abs.mul (hg.continuousAt.comp (he y h).continuousAt)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds h] with t ht'
    exact indicator_of_mem ht' _
  · have hy : y ∉ e.symm '' tsupport g := by
      rintro ⟨x, hx, rfl⟩
      exact h (e.map_target (ht hx))
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hy] with t ht'
    exact not_ne_iff.mp (fun hn => ht' (hm hn))

theorem chartDensity_centre (e : OpenPartialHomeomorph E E) (g : E → ℝ) {x : E}
    (hx : x ∈ e.target)
    (hd : fderiv ℝ e (e.symm x) = ContinuousLinearMap.id ℝ E) :
    chartDensity e g (e.symm x) = g x := by
  rw [chartDensity, indicator_of_mem (e.map_target hx), hd, e.right_inv hx]
  change |LinearMap.det (LinearMap.id (R := ℝ) (M := E))| * g x = g x
  simp

theorem chartDensity_nonneg (e : OpenPartialHomeomorph E E) {g : E → ℝ}
    (hg : ∀ x, 0 ≤ g x) (y : E) : 0 ≤ chartDensity e g y :=
  indicator_nonneg (fun t _ => mul_nonneg (abs_nonneg _) (hg (e t))) y

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem chartDensity_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) (he : ∀ y ∈ e.source, ContDiffAt ℝ 1 e y)
    (g : E → ℝ) (ht : tsupport g ⊆ e.target)
    (f F : E → Four) (hf : ∀ y ∈ e.source, f (e y) = F y) (ε : ℝ) :
    (∫ x, g x * deltaApprox ε (f x) ∂μ) =
      ∫ y, chartDensity e g y * deltaApprox ε (F y) ∂μ := by
  have h₁ : ∀ x ∉ e.target, g x * deltaApprox ε (f x) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h)), zero_mul]
  have h₂ : ∀ y ∉ e.source, chartDensity e g y * deltaApprox ε (F y) = 0 := by
    intro y hy
    rw [chartDensity, indicator_of_notMem hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h₁,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
      integral_target_eq_integral_abs_det_fderiv_smul μ (f := e) (f' := fderiv ℝ e)
        (fun y hy => ((he y hy).differentiableAt one_ne_zero).hasFDerivAt)]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro y hy
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, hf y hy, chartDensity, indicator_of_mem hy]

end QG.Scalar.Scattering
