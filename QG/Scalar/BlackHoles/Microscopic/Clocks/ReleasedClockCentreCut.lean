import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockCentreFourier

/-! The limit in the canonical momentum law comes from Fourier transform only
in the centre coordinate, even when the other parameters carry an arbitrary measure. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal FourierTransform Topology InnerProductSpace
open QG.ScalarModel
open QG.Canonical.ReleasedColumn (momentumFourier)
open QG.Scalar.Microscopic.ClockFibreL2 (hilbertProductFubini hilbertProductFubini_ae ae_memLp_fibreSection)

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open private momentumScale momentumScale_ne momentumNormalization momentumNormalization_ne
  cropped cropped_memLp cropped_fourier_ae from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open QG.Scalar.Binding.BindingSourceFubini (indicatorL2)

set_option autoImplicit false

variable {H : Hilbert}

local instance centreMeasurableSpace : MeasurableSpace H.E := borel _
local instance centreBorelSpace : BorelSpace H.E := ⟨rfl⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

abbrev CentreL2 (H : Hilbert) := Lp H.E 2 (volume : Measure Space3)

private abbrev scaleMeasure := (volume : Measure Space3).map (momentumScale • ·)

private theorem scale_preserving :
    MeasurePreserving (momentumScale • ·) (volume : Measure Space3) scaleMeasure :=
  ⟨measurable_const_smul _, rfl⟩

private theorem scaleMeasure_le :
    scaleMeasure ≤ ENNReal.ofReal (abs (momentumScale ^ Module.finrank ℝ Space3)⁻¹) •
      (volume : Measure Space3) :=
  le_of_eq (Measure.map_addHaar_smul volume momentumScale_ne)

private def scaleLp : CentreL2 H →L[ℝ] CentreL2 H :=
  (Lp.compMeasurePreservingₗᵢ ℝ (p := 2) _ scale_preserving).toContinuousLinearMap ∘L
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top scaleMeasure_le

/-- The physical Fourier normalization and scale of the literal momentum formula. -/
def centreMomentum : CentreL2 H →L[ℝ] CentreL2 H :=
  momentumNormalization • (scaleLp ∘L
    ((Lp.fourierTransformₗᵢ Space3 H.E).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ))

theorem centreMomentum_ae (g : CentreL2 H) :
    centreMomentum g =ᵐ[volume] fun p => momentumNormalization • (𝓕 g : CentreL2 H)
      (momentumScale • p) := by
  let f : CentreL2 H := 𝓕 g
  let s : Lp H.E 2 scaleMeasure := Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top scaleMeasure_le f
  have h := scale_preserving.quasiMeasurePreserving.ae
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top scaleMeasure_le f)
  filter_upwards [Lp.coeFn_smul momentumNormalization (scaleLp f),
    Lp.coeFn_compMeasurePreserving s scale_preserving, h] with p hp hs hf
  change (momentumNormalization • scaleLp f) p = momentumNormalization • f (momentumScale • p)
  change scaleLp f p = s (momentumScale • p) at hs
  change s (momentumScale • p) = f (momentumScale • p) at hf
  rw [hp, Pi.smul_apply, hs, hf]

section Product

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def cropSet (n : ℕ) : Set (X × Space3) := {p | ‖p.2‖ ≤ (n : ℝ)}

private theorem cropSet_measurable (n : ℕ) : MeasurableSet (cropSet (X := X) n) :=
  measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const

private def cropProduct (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) (n : ℕ) :
    Lp H.E 2 (μ.prod (volume : Measure Space3)) := indicatorL2 (cropSet_measurable n) g

private theorem cropProduct_ae (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) (n : ℕ) :
    cropProduct g n =ᵐ[μ.prod (volume : Measure Space3)] (cropSet n).indicator g :=
  QG.Scalar.Binding.BindingSourceFubini.indicatorL2_ae (cropSet_measurable n) g

private theorem cropProduct_tendsto (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) :
    Tendsto (cropProduct g) atTop (𝓝 g) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  let D (n : ℕ) (p : X × Space3) := ‖(cropSet n).indicator g p - g p‖ ^ 2
  have hI : Integrable (fun p : X × Space3 => ‖g p‖ ^ 2) (μ.prod (volume : Measure Space3)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hlim : Tendsto (fun n => ∫ p, D n p ∂μ.prod (volume : Measure Space3)) atTop (𝓝 (0 : ℝ)) := by
    rw [← integral_zero]
    refine tendsto_integral_of_dominated_convergence (fun p : X × Space3 => ‖g p‖ ^ 2) ?_ hI ?_ ?_
    · intro n
      exact ((((Lp.aestronglyMeasurable g).indicator (cropSet_measurable n)).sub
        (Lp.aestronglyMeasurable g)).norm.pow _)
    · intro n
      exact ae_of_all _ fun p => by
        by_cases h : p ∈ cropSet n <;> simp [D, h]
    · exact ae_of_all _ fun p => by
        obtain ⟨m, hm⟩ := exists_nat_ge ‖p.2‖
        apply tendsto_const_nhds.congr'
        exact (eventually_ge_atTop m).mono fun n hn => by
          have h : p ∈ cropSet n := hm.trans (by exact_mod_cast hn)
          simp [D, h]
  have hr := (Real.continuousAt_rpow_const 0 (2 : ℝ)⁻¹ (Or.inr (by norm_num))).tendsto.comp hlim
  have ht : Tendsto (fun n => (∫ p, D n p ∂μ.prod (volume : Measure Space3)) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using hr
  refine ht.congr fun n => ?_
  rw [Lp.dist_def, eLpNorm_congr_ae ((cropProduct_ae g n).sub ae_eq_rfl)]
  change (∫ p, D n p ∂μ.prod (volume : Measure Space3)) ^ (2 : ℝ)⁻¹ =
    lpNorm ((cropSet n).indicator g - (g : X × Space3 → H.E)) 2 (μ.prod (volume : Measure Space3))
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (((Lp.aestronglyMeasurable g).indicator (cropSet_measurable n)).sub (Lp.aestronglyMeasurable g))]
  simp only [D, ENNReal.toReal_ofNat, Real.rpow_ofNat, Pi.sub_apply]

/-- Fourier analysis along the centre, leaving the entire parameter space in place. -/
def productCentreMomentum (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) : Lp H.E 2 (μ.prod (volume : Measure Space3)) :=
  hilbertProductFubini.symm (centreMomentum.compLp (hilbertProductFubini g))

private theorem productCentreMomentum_continuous :
    Continuous (productCentreMomentum (H := H) (μ := μ)) := by
  let C := hilbertProductFubini (H := H.E) (μ := μ) (ν := (volume : Measure Space3))
  let T := (centreMomentum (H := H)).compLpL 2 μ
  change Continuous (fun g => C.symm (T (C g)))
  exact C.symm.continuous.comp (T.continuous.comp C.continuous)

theorem productCentreMomentum_sections (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) :
    ∀ᵐ u ∂μ, (fun p => productCentreMomentum g (u,p)) =ᵐ[volume]
      centreMomentum (hilbertProductFubini g u) := by
  have h := hilbertProductFubini_ae (productCentreMomentum g)
  change ∀ᵐ u ∂μ, hilbertProductFubini
    (hilbertProductFubini.symm (centreMomentum.compLp (hilbertProductFubini g))) u =ᵐ[volume]
      fun p => productCentreMomentum g (u,p) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h, centreMomentum.coeFn_compLp' (hilbertProductFubini g)] with u hu hv
  exact hu.symm.trans (EventuallyEq.of_eq (congrArg (fun z : CentreL2 H => (z : Space3 → H.E)) hv))

theorem croppedMomentum_measurable {g : X × Space3 → H.E} (hg : Measurable g) (n : ℕ) :
    Measurable (fun p : X × Space3 => momentumFourier (H := H) (cropped (fun y => g (p.1,y)) n) p.2) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hi : Measurable (fun q : (X × Space3) × Space3 =>
      cis (-⟪q.2,q.1.2⟫_ℝ) • (cropSet n).indicator g (q.1.1,q.2)) :=
    (hcis.measurable.comp (measurable_snd.inner (measurable_snd.comp measurable_fst)).neg).smul
      ((hg.indicator (cropSet_measurable n)).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hi.stronglyMeasurable.integral_prod_right'.measurable.const_smul _

private theorem productCentreMomentum_crop_ae (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) (n : ℕ) :
    productCentreMomentum (cropProduct g n) =ᵐ[μ.prod (volume : Measure Space3)]
      fun p => momentumFourier (H := H) (cropped (fun y => g (p.1,y)) n) p.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (croppedMomentum_measurable (Lp.stronglyMeasurable g).measurable n))).mpr
  filter_upwards [productCentreMomentum_sections (cropProduct g n),
    hilbertProductFubini_ae (cropProduct g n),
    Measure.ae_ae_eq_curry_of_prod (cropProduct_ae g n), ae_memLp_fibreSection (Lp.memLp g)]
    with u hcentre hslice hcrop hg
  have hs : hilbertProductFubini (cropProduct g n) u =
      (cropped_memLp hg n).toLp (cropped (fun y => g (u,y)) n) := by
    apply Lp.ext
    filter_upwards [hslice, hcrop, (cropped_memLp hg n).coeFn_toLp] with y h₁ h₂ h₃
    exact h₁.trans (h₂.trans ((by simp only [Function.curry, cropSet, mem_ofPred_eq, indicator_apply,
      cropped] : Function.curry ((cropSet n).indicator g) u y = cropped (fun z => g (u,z)) n y).trans h₃.symm))
  rw [hs] at hcentre
  exact hcentre.trans ((centreMomentum_ae _).trans (cropped_fourier_ae hg n).symm)

theorem productCentreMomentum_tendsto (g : Lp H.E 2 (μ.prod (volume : Measure Space3))) :
    Tendsto (fun n : ℕ => eLpNorm ((fun p : X × Space3 =>
      momentumFourier (H := H) (cropped (fun y => g (p.1,y)) n) p.2) - (productCentreMomentum g : X × Space3 → H.E))
      2 (μ.prod (volume : Measure Space3))) atTop (𝓝 0) := by
  have ht := (productCentreMomentum_continuous.tendsto g).comp (cropProduct_tendsto g)
  have he := ht.edist (tendsto_const_nhds (x := productCentreMomentum g))
  rw [edist_self] at he
  refine he.congr fun n => ?_
  change edist (productCentreMomentum (cropProduct g n)) (productCentreMomentum g) = _
  rw [Lp.edist_def, eLpNorm_congr_ae ((productCentreMomentum_crop_ae g n).sub ae_eq_rfl)]

end Product

end QG.Scalar.Microscopic.ReleasedClockResolution
