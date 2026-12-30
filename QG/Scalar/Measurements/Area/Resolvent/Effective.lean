import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockSpectralMoments

/-! A scalar representative of the summed density of one angular displacement orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ComplexConjugate ENNReal NNReal SchwartzMap

namespace QG.Scalar.Measurements.Area.Resolvent

open private angular_continuous from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private volume_ac tomita_congr transform1_reflect_conj
  from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

/-- Tonelli's formula for a nonnegative density with summable masses. -/
theorem integrable_density_sum {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {μ : Measure α} {g : ι → α → ℝ} (hm : ∀ j, Measurable (g j)) (hg : ∀ j x, 0 ≤ g j x)
    (hi : ∀ j, Integrable (g j) μ) (hs : Summable (fun j => ∫ x, g j x ∂μ)) :
    (∀ᵐ x ∂μ, Summable (fun j => g j x)) ∧ Integrable (fun x => ∑' j, g j x) μ := by
  let a (j : ι) (x : α) := ENNReal.ofReal (g j x)
  have hmass (j : ι) : ∫⁻ x, a j x ∂μ = ENNReal.ofReal (∫ x, g j x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (hg j))).symm
  have ha (j : ι) : Measurable (a j) := (hm j).ennreal_ofReal
  have hfin : (∫⁻ x, ∑' j, a j x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (ha j).aemeasurable), show (fun j => ∫⁻ x, a j x ∂μ) =
      (fun j => ENNReal.ofReal (∫ x, g j x ∂μ)) from funext hmass,
      ← ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg (hg j)) hs]
    exact ENNReal.ofReal_ne_top
  have hAE := ae_lt_top (Measurable.tsum ha) hfin
  have hsAE : ∀ᵐ x ∂μ, Summable (fun j => g j x) := hAE.mono fun x hx => by
    let r (j : ι) : ℝ≥0 := ⟨g j x, hg j x⟩
    have hEq (j : ι) : a j x = (r j : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (hg j x)
    simp_rw [hEq] at hx
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)
  refine ⟨hsAE, ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩⟩
  have he : (fun x => ‖∑' j, g j x‖ₑ) =ᵐ[μ] fun x => ∑' j, a j x := by
    filter_upwards [hsAE] with x hx
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hg j x) hx, ← ofReal_norm,
      Real.norm_of_nonneg (tsum_nonneg fun j => hg j x)]
  exact (lintegral_congr_ae he).trans_lt (lt_top_iff_ne_top.mpr hfin)

private theorem test_measurable (f : AreaMonopoleLogitTest) : Measurable (transform1 f.1) := by
  let F : 𝓢(ℝ, ℂ) := (f.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.2.2)
  have hF : areaMonopoleLogitTransform F = transform1 f.1 :=
    funext (areaMonopoleLogitTransform_ofReal (f.2.2.continuous.integrable_of_hasCompactSupport f.2.1))
  rw [← hF]
  exact (angular_continuous F).measurable

/-- The summed real-test Fourier density, with the original normalization in each mode. -/
def angularLogitDensity {ι : Type*} (f : ι → AreaMonopoleLogitTest) (p : ℝ) : ℝ :=
  ∑' j, ‖transform1 (f j).1 p‖ ^ 2

private theorem testSquare_even (f : AreaMonopoleLogitTest) (p : ℝ) :
    ‖transform1 f.1 (-p)‖ ^ 2 = ‖transform1 f.1 p‖ ^ 2 := by
  have hf := transform1_reflect_conj (f.2.2.continuous.integrable_of_hasCompactSupport f.2.1) p
  simpa only [Complex.norm_conj] using congrArg (fun z : ℂ => ‖z‖ ^ 2) hf

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

/-- A scalar real-space vector with the exact spectral density of the angular
sum of a single real displacement orbit. -/
theorem exists_effective_logit_displacement {ι : Type*} [Countable ι]
    (B : FlatInverse e H I) (t : ℝ) (f : ι → AreaMonopoleLogitTest)
    (hMass : Summable (fun j => ∫ p, ‖transform1 (f j).1 p‖ ^ 2 ∂areaMonopoleLogitMeasure c)) :
    ∃ u : areaMonopolePhysicalLogitRealSpan B t,
      (fun p => (areaMonopoleLogitPhysicalEquiv B t).symm (u : AreaMonopoleOneBody B t) p)
        =ᵐ[volume] (fun p => ((Real.sqrt (angularLogitDensity f p)) : ℂ)) := by
  let ρ := angularLogitDensity f
  let g (p : ℝ) : ℂ := Real.sqrt (ρ p)
  have hm : Measurable ρ := Measurable.tsum fun j => (test_measurable (f j)).norm.pow_const 2
  have hgm : Measurable g := Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hm)
  have hnon (p : ℝ) : 0 ≤ ρ p := tsum_nonneg fun _ => sq_nonneg _
  have heven (p : ℝ) : ρ (-p) = ρ p := tsum_congr fun j => testSquare_even (f j) p
  have hInt (j : ι) : Integrable (fun p => ‖transform1 (f j).1 p‖ ^ 2) (areaMonopoleLogitMeasure c) := by
    let v := areaMonopoleLogitTestFrequency c (f j)
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)).congr
      ((areaMonopoleLogitTestFrequency_ae c (f j)).mono fun p hp => congrArg (fun z : ℂ => ‖z‖ ^ 2) hp)
  have hρ : Integrable ρ (areaMonopoleLogitMeasure c) := (integrable_density_sum
    (fun j => (test_measurable (f j)).norm.pow_const 2) (fun _ _ => sq_nonneg _) hInt hMass).2
  have hSq (p : ℝ) : ‖g p‖ ^ 2 = ρ p := by
    rw [show g p = ((Real.sqrt (ρ p)) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hnon p)]
  have hLp : MemLp g 2 (areaMonopoleLogitMeasure c) :=
    (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr (by simpa only [hSq] using hρ)
  let v := hLp.toLp g
  have hvg : (v : ℝ → ℂ) =ᵐ[volume] g := (volume_ac c).ae_eq hLp.coeFn_toLp
  have hFixed : v ∈ closure (areaMonopoleLogitRealTests c) := by
    apply (areaMonopoleLogitRealSpan_mem_iff_fixed c v).mpr
    refine hvg.trans (EventuallyEq.trans (ae_of_all _ fun p => ?_) (tomita_congr hvg).symm)
    change ((Real.sqrt (ρ p)) : ℂ) = conj ((Real.sqrt (ρ (-p))) : ℂ)
    rw [heven, Complex.conj_ofReal]
  let U := areaMonopoleLogitPhysicalEquiv B t
  have hu : U v ∈ areaMonopolePhysicalLogitRealSpan B t := by
    change U v ∈ (areaMonopolePhysicalLogitRealSpan B t : Set (AreaMonopoleOneBody B t))
    rw [← areaMonopoleLogitPhysicalEquiv_realSpan]
    exact ⟨v, hFixed, rfl⟩
  refine ⟨⟨U v, hu⟩, ?_⟩
  change (U.symm (U v) : ℝ → ℂ) =ᵐ[volume] g
  rw [U.symm_apply_apply]
  exact hvg

end QG.Scalar.Measurements.Area.Resolvent
