import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockReserveFibres

/-! Hilbert-valued centre Fourier analysis over the unchanged parameter measure. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal FourierTransform Topology
open QG.ScalarModel
open QG.Canonical.ReleasedColumn (momentumFourier)

namespace QG.Scalar.Microscopic.ClockFibreL2

open private memLp_two_iff eLpNorm_two_pow from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

set_option autoImplicit false

section Product

variable {H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite ν] [IsSeparable ν]

omit [CompleteSpace H] in
private theorem curryIndicator (s : Set X) (hs : MeasurableSet s) (hμs : μ s < ∞)
    (v : Lp H 2 ν) :
    indicatorConstLp 2 hs hμs.ne v ∈ Set.range (productCurryₗᵢ (μ := μ) (ν := ν)) := by
  let F : X × Y → H := (Prod.fst ⁻¹' s).indicator (fun p => v p.2)
  have hF : AEStronglyMeasurable F (μ.prod ν) :=
    ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).aestronglyMeasurable.indicator
      (measurable_fst hs)
  have hSlice (u : X) :
      (∫⁻ y, ‖F (u,y)‖ₑ ^ (2 : ℕ) ∂ν) = s.indicator (fun _ => ‖v‖ₑ ^ (2 : ℕ)) u := by
    by_cases hu : u ∈ s
    · have hval (y : Y) : F (u,y) = v y :=
        indicator_of_mem (show (u,y) ∈ Prod.fst ⁻¹' s from hu) _
      simp_rw [hval, indicator_of_mem hu, ← eLpNorm_two_pow (Lp.aestronglyMeasurable v), Lp.enorm_def]
    · have hval (y : Y) : F (u,y) = 0 :=
        indicator_of_notMem (show (u,y) ∉ Prod.fst ⁻¹' s from hu) _
      simp [hval, hu]
  have hmem : MemLp F 2 (μ.prod ν) := by
    apply (memLp_two_iff hF).mpr
    rw [lintegral_prod _ (hF.enorm.pow_const (2 : ℕ))]
    simp_rw [hSlice]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (enorm_lt_top (x := v))) hμs
  refine ⟨hmem.toLp F, Lp.ext ?_⟩
  filter_upwards [ae_productCurry_coe (hmem.toLp F),
    Measure.ae_ae_eq_curry_of_prod hmem.coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := v)] with u hc hf hv
  change productCurryₗᵢ (hmem.toLp F) u = indicatorConstLp 2 hs hμs.ne v u
  rw [hv]
  apply Lp.ext
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu]
    filter_upwards [hc, hf] with y h₁ h₂
    have hF : F (u,y) = v y :=
      indicator_of_mem (show (u,y) ∈ Prod.fst ⁻¹' s from hu) (fun p : X × Y => v p.2)
    exact h₁.trans (h₂.trans hF)
  · rw [indicator_of_notMem hu]
    filter_upwards [hc, hf, Lp.coeFn_zero (E := H) (p := 2) (μ := ν)] with y h₁ h₂ hz
    have hF : F (u,y) = 0 :=
      indicator_of_notMem (show (u,y) ∉ Prod.fst ⁻¹' s from hu) (fun p : X × Y => v p.2)
    exact h₁.trans (h₂.trans (hF.trans hz.symm))

/-- The Hilbert-valued product chart is onto the whole space of square-integrable sections. -/
def hilbertProductFubini : Lp H 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp H 2 ν) 2 μ := by
  let T := productCurryₗᵢ (H := H) (μ := μ) (ν := ν)
  refine LinearIsometryEquiv.ofSurjective T fun v => ?_
  have hClosed : IsClosed (Set.range T) :=
    T.isometry.antilipschitzWith.isClosed_range T.isometry.uniformContinuous
  refine Lp.induction (p := 2) ENNReal.ofNat_ne_top (fun u => u ∈ Set.range T) ?_ ?_ hClosed v
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact curryIndicator s hs hμs c
  · rintro f g hf hg _ ⟨u, hu⟩ ⟨v, hv⟩
    rw [← hu, ← hv]
    exact ⟨u + v, T.map_add u v⟩

theorem hilbertProductFubini_ae (g : Lp H 2 (μ.prod ν)) :
    ∀ᵐ u ∂μ, hilbertProductFubini g u =ᵐ[ν] fun y => g (u,y) :=
  ae_productCurry_coe g

end Product

end QG.Scalar.Microscopic.ClockFibreL2
