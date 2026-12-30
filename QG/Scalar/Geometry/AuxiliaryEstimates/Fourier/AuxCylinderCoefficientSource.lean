import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution

/-! The coefficient source norm controls multiplication on the full
cylindrical L² space. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance cylinderCoefficientSFinite : SFinite phaseFrequencyMeasure := by unfold phaseFrequencyMeasure; infer_instance

private theorem coefficient_measurable (s : ℕ) (f : HarmonicLp 1) :
    Measurable (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) :=
  measurable_from_prod_countable_right (sourceDensity_measurable s f)

private theorem sourceL1_bound (s : ℕ) (f : HarmonicLp 1) :
    eLpNorm (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) 1 phaseFrequencyMeasure ≤ ‖f‖ₑ := by
  let F (p : PhaseFrequency) := sourceDensity s f p.1 p.2
  have hf : Measurable F := coefficient_measurable s f
  have he : eLpNorm F 1 phaseFrequencyMeasure = modeSourceNorm 0 1 (sourceDensity s f) := by
    rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, phaseFrequencyMeasure,
      lintegral_prod _ hf.enorm.aemeasurable, lintegral_count]
    simp only [modeSourceNorm, F]
    apply tsum_congr
    intro l
    rw [show weightedMode 0 (sourceDensity s f) l = sourceDensity s f l by
      funext k
      simp [weightedMode, auxModeWeight],
      eLpNorm_one_eq_lintegral_enorm (sourceDensity_measurable s f l).aestronglyMeasurable]
  change eLpNorm F 1 phaseFrequencyMeasure ≤ _
  rw [he, ← modeSourceNorm_sourceDensity s f]
  exact modeSourceNorm_order_mono (Nat.zero_le s) 1 (sourceDensity s f)

private theorem sourceL1_memLp (s : ℕ) (f : HarmonicLp 1) :
    MemLp (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) 1 phaseFrequencyMeasure :=
  (sourceL1_bound s f).trans_lt enorm_lt_top

private theorem sourceL1_ae_of_sections {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ l : ℤ, (fun k => f (l, k)) =ᵐ[volume] fun k => g (l, k)) :
    f =ᵐ[phaseFrequencyMeasure] g :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr (Measure.ae_count_iff.mpr h)

private def sourceToCylinderL1Linear (s : ℕ) : HarmonicLp 1 →ₗ[ℂ] CylinderL1 where
  toFun f := (sourceL1_memLp s f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(sourceL1_memLp s (f + g)).coeFn_toLp, (sourceL1_memLp s f).coeFn_toLp,
      (sourceL1_memLp s g).coeFn_toLp,
      Lp.coeFn_add ((sourceL1_memLp s f).toLp _) ((sourceL1_memLp s g).toLp _),
      sourceL1_ae_of_sections (coefficient_measurable s (f + g))
        ((coefficient_measurable s f).add (coefficient_measurable s g)) (sourceDensity_add s f g)]
      with p ha hf hg hadd hs
    simpa only [ha, hf, hg, hadd, Pi.add_apply] using hs
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(sourceL1_memLp s (a • f)).coeFn_toLp, (sourceL1_memLp s f).coeFn_toLp,
      Lp.coeFn_smul a ((sourceL1_memLp s f).toLp _),
      sourceL1_ae_of_sections (coefficient_measurable s (a • f))
        ((coefficient_measurable s f).const_smul a) (sourceDensity_smul s a f)]
      with p ha hf hsmul hs
    simpa only [ha, hf, hsmul, Pi.smul_apply, RingHom.id_apply] using hs

/-- Forget the weight in the harmonic L¹ source norm and form the
single integrable density on counting measure times Lebesgue measure. -/
def sourceToCylinderL1 (s : ℕ) : HarmonicLp 1 →L[ℂ] CylinderL1 :=
  (sourceToCylinderL1Linear s).mkContinuous 1 fun f => by
    change ‖(sourceL1_memLp s f).toLp _‖ ≤ _
    rw [one_mul, ← toReal_enorm (x := (sourceL1_memLp s f).toLp _), Lp.enorm_toLp]
    exact ENNReal.toReal_mono enorm_ne_top (sourceL1_bound s f)

theorem sourceToCylinderL1_ae (s : ℕ) (f : HarmonicLp 1) :
    ⇑(sourceToCylinderL1 s f) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s f p.1 p.2 :=
  (sourceL1_memLp s f).coeFn_toLp

theorem sourceToCylinderL1_norm_le (s : ℕ) : ‖sourceToCylinderL1 s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    change ‖(sourceL1_memLp s f).toLp _‖ ≤ _
    rw [one_mul, ← toReal_enorm (x := (sourceL1_memLp s f).toLp _), Lp.enorm_toLp]
    exact ENNReal.toReal_mono enorm_ne_top (sourceL1_bound s f)

/-- The real-space product uses the spatial Fourier normalization once. -/
def normalizedCylinderCoefficient (s : ℕ) : HarmonicLp 1 →L[ℂ] CylinderL1 :=
  (auxFourierNormalization : ℂ) • sourceToCylinderL1 s

theorem normalizedCylinderCoefficient_ae (s : ℕ) (f : HarmonicLp 1) :
    ⇑(normalizedCylinderCoefficient s f) =ᵐ[phaseFrequencyMeasure]
      fun p => (auxFourierNormalization : ℂ) * sourceDensity s f p.1 p.2 := by
  change ⇑((auxFourierNormalization : ℂ) • sourceToCylinderL1 s f) =ᵐ[phaseFrequencyMeasure] _
  filter_upwards [Lp.coeFn_smul (auxFourierNormalization : ℂ) (sourceToCylinderL1 s f), sourceToCylinderL1_ae s f]
    with p h hp
  rw [h, Pi.smul_apply, hp, smul_eq_mul]

theorem normalizedCylinderCoefficient_norm_le (s : ℕ) (f : HarmonicLp 1) :
    ‖normalizedCylinderCoefficient s f‖ ≤ |auxFourierNormalization| * ‖f‖ := by
  have hf := (sourceToCylinderL1 s).le_opNorm f
  change ‖(auxFourierNormalization : ℂ) • sourceToCylinderL1 s f‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (hf.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (sourceToCylinderL1_norm_le s) (norm_nonneg f))) (abs_nonneg _)

end QG.Scalar.Geometry.AuxiliaryPrice
