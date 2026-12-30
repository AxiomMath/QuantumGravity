import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyColumns
import QG.Scalar.Scattering.AnnularFrames.CellAnnularRegularOrbit

/-! Regular rotation waves in disjoint physical length windows. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

set_option maxHeartbeats 700000

instance sortedTripleLengthFinite (b : Bool) : IsFiniteMeasure (sortedTriplePieceLengthMeasure b) :=
  ⟨sortedTriplePieceLengthMeasure_univ b ▸ measure_lt_top _ _⟩

private def windowIndicator (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : Lp (FixedTotalSpin 1) 2 (sortedTriplePieceLengthMeasure b) :=
  indicatorConstLp 2 hs (measure_ne_top _ _) (tripleBodyColumn odd)

/-- Norm of the unnormalised screened spin column on a length window. -/
def tripleWindowNorm (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : ℝ := ‖windowIndicator b odd hs‖

private theorem windowNorm_pos (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    0 < tripleWindowNorm b odd hs := by
  change 0 < ‖indicatorConstLp 2 hs (measure_ne_top (sortedTriplePieceLengthMeasure b) s)
    (tripleBodyColumn odd)‖
  rw [norm_indicatorConstLp (by norm_num) (by simp)]
  have hm : 0 < (sortedTriplePieceLengthMeasure b).real s :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  exact mul_pos (norm_pos_iff.mpr (tripleBodyColumn_ne_zero odd)) (Real.rpow_pos_of_pos hm _)

private def normalizedWindow (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) : Lp (FixedTotalSpin 1) 2 (sortedTriplePieceLengthMeasure b) :=
  ((tripleWindowNorm b odd hs)⁻¹ : ℝ) • windowIndicator b odd hs

private theorem norm_normalizedWindow (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    ‖normalizedWindow b odd hs‖ = 1 := by
  have h := windowNorm_pos b odd hs hp
  rw [normalizedWindow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le)]
  exact inv_mul_cancel₀ h.ne'

private theorem ae_normalizedWindow (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) :
    ⇑(normalizedWindow b odd hs) =ᵐ[sortedTriplePieceLengthMeasure b]
      s.indicator (fun _ => (tripleWindowNorm b odd hs)⁻¹ • tripleBodyColumn odd) := by
  filter_upwards [Lp.coeFn_smul (tripleWindowNorm b odd hs)⁻¹ (windowIndicator b odd hs),
    indicatorConstLp_coeFn (hs := hs) (hμs := measure_ne_top (sortedTriplePieceLengthMeasure b) s)
      (p := 2) (c := tripleBodyColumn odd)] with d he hd
  rw [normalizedWindow, he, Pi.smul_apply, show windowIndicator b odd hs d = _ from hd]
  by_cases h : d ∈ s <;> simp [h]

private theorem eLpNorm_spinProduct (b : Bool) (f : RotationWaves ℂ)
    (u : Lp (FixedTotalSpin 1) 2 (sortedTriplePieceLengthMeasure b)) :
    eLpNorm (fun z => f z.1 • u z.2) 2 (tripleCoefficientMeasure b) =
      eLpNorm f 2 vacancySO3Haar * eLpNorm u 2 (sortedTriplePieceLengthMeasure b) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hu := (Lp.stronglyMeasurable u).measurable
  have hz : Measurable (fun z : VacancySO3 × sortedTriplePieceLengths b => f z.1 • u z.2) :=
    (hf.comp measurable_fst).smul (hu.comp measurable_snd)
  simp only [tripleCoefficientMeasure,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) hz.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) hu.aestronglyMeasurable,
    enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2 : ℝ≥0∞).toReal)]
  rw [lintegral_prod_mul (hf.enorm.pow_const _).aemeasurable (hu.enorm.pow_const _).aemeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem memLp_spinProduct (b : Bool) (f : RotationWaves ℂ)
    (u : Lp (FixedTotalSpin 1) 2 (sortedTriplePieceLengthMeasure b)) :
    MemLp (fun z => f z.1 • u z.2) 2 (tripleCoefficientMeasure b) := by
  rw [memLp_iff, eLpNorm_spinProduct]
  exact ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (Lp.memLp u).eLpNorm_lt_top

private def windowLp (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (f : RotationWaves ℂ) : Lp (FixedTotalSpin 1) 2 (tripleCoefficientMeasure b) :=
  (memLp_spinProduct b f (normalizedWindow b odd hs)).toLp _

private theorem ae_windowLp (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (f : RotationWaves ℂ) :
    ⇑(windowLp b odd hs f) =ᵐ[tripleCoefficientMeasure b]
      fun z => f z.1 • normalizedWindow b odd hs z.2 :=
  MemLp.coeFn_toLp (memLp_spinProduct b f (normalizedWindow b odd hs))

private theorem windowLp_screen (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (f : RotationWaves ℂ) :
    ∀ᵐ z ∂tripleCoefficientMeasure b,
      SpinScreened (tripleBodyMomentum b z.2) ((windowLp b odd hs f) z).ofLp := by
  have hu : ∀ᵐ z ∂tripleCoefficientMeasure b, normalizedWindow b odd hs z.2 =
      s.indicator (fun _ => (tripleWindowNorm b odd hs)⁻¹ • tripleBodyColumn odd) z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := vacancySO3Haar)).ae (ae_normalizedWindow b odd hs)
  filter_upwards [ae_windowLp b odd hs f, hu] with z hz hzu
  rw [hz, hzu]
  by_cases hm : z.2 ∈ s
  · rw [Set.indicator_of_mem hm]
    have he (r : ℝ) (v : FixedTotalSpin 1) : r • v = (r : ℂ) • v := (algebraMap_smul ℂ r v).symm
    simp only [he, WithLp.ofLp_smul]
    intro l i
    exact screen_smul (f z.1) (screen_smul _ (tripleBodyColumn_screen b odd z.2 l i))
  · simp only [Set.indicator_of_notMem hm, smul_zero, WithLp.ofLp_zero]
    intro l i
    exact screen_zero _

private def windowWaveClass (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (f : RotationWaves ℂ) : TripleBodyScreenLp b :=
  ⟨windowLp b odd hs f, windowLp_screen b odd hs f⟩

private theorem ae_windowWaveClass (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (f : RotationWaves ℂ) :
    ⇑(windowWaveClass b odd hs f).val =ᵐ[tripleCoefficientMeasure b]
      fun z => f z.1 • normalizedWindow b odd hs z.2 :=
  ae_windowLp b odd hs f

/-- On one positive-mass length window, a normalized spin column gives
an isometric copy of the Haar regular wave space in the exact body measure. -/
def tripleWindowEmbedding (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) :
    RotationWaves ℂ →ₗᵢ[ℂ] TripleBodyScreenLp b where
  toFun := windowWaveClass b odd hs
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_windowWaveClass b odd hs (f + g), ae_windowWaveClass b odd hs f,
      ae_windowWaveClass b odd hs g,
      (Measure.quasiMeasurePreserving_fst (ν := sortedTriplePieceLengthMeasure b)).ae (Lp.coeFn_add f g),
      Lp.coeFn_add (windowWaveClass b odd hs f).val (windowWaveClass b odd hs g).val]
      with z hfg hf hg hadd hsum
    change (windowWaveClass b odd hs (f + g)).val z =
      ((windowWaveClass b odd hs f).val + (windowWaveClass b odd hs g).val) z
    rw [hfg, hsum, Pi.add_apply, hf, hg, hadd, Pi.add_apply, add_smul]
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_windowWaveClass b odd hs (a • f), ae_windowWaveClass b odd hs f,
      (Measure.quasiMeasurePreserving_fst (ν := sortedTriplePieceLengthMeasure b)).ae (Lp.coeFn_smul a f),
      Lp.coeFn_smul a (windowWaveClass b odd hs f).val] with z haf hf hs₁ hs₂
    change (windowWaveClass b odd hs (a • f)).val z = (a • (windowWaveClass b odd hs f).val) z
    rw [haf, hs₂, Pi.smul_apply, hf, hs₁, Pi.smul_apply, smul_assoc]
  norm_map' f := by
    change ‖(windowWaveClass b odd hs f).val‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ae_windowWaveClass b odd hs f),
      eLpNorm_spinProduct, ENNReal.toReal_mul]
    change ‖f‖ * ‖normalizedWindow b odd hs‖ = ‖f‖
    rw [norm_normalizedWindow b odd hs hp, mul_one]

theorem ae_tripleWindowEmbedding (b odd : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ⇑(tripleWindowEmbedding b odd hs hp f).val =ᵐ[tripleCoefficientMeasure b]
      fun z => f z.1 • s.indicator (fun _ => (tripleWindowNorm b odd hs)⁻¹ • tripleBodyColumn odd) z.2 := by
  filter_upwards [ae_windowWaveClass b odd hs f,
    (Measure.quasiMeasurePreserving_snd (μ := vacancySO3Haar)).ae (ae_normalizedWindow b odd hs)] with z hz hu
  change (windowWaveClass b odd hs f).val z = _
  rw [hz, hu]

theorem tripleWindowEmbedding_orthogonal (b odd : Bool)
    {s t : Set (sortedTriplePieceLengths b)} (hd : Disjoint s t)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hp : 0 < sortedTriplePieceLengthMeasure b s) (hq : 0 < sortedTriplePieceLengthMeasure b t)
    (f g : RotationWaves ℂ) :
    ⟪tripleWindowEmbedding b odd hs hp f, tripleWindowEmbedding b odd ht hq g⟫_ℂ = 0 := by
  change ⟪(tripleWindowEmbedding b odd hs hp f).val,
    (tripleWindowEmbedding b odd ht hq g).val⟫_ℂ = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_tripleWindowEmbedding b odd hs hp f, ae_tripleWindowEmbedding b odd ht hq g]
    with z hf hg
  rw [hf, hg]
  by_cases hz : z.2 ∈ s
  · have hn : z.2 ∉ t := fun h => Set.disjoint_left.mp hd hz h
    simp [Set.indicator_of_notMem hn]
  · simp [Set.indicator_of_notMem hz]

end QG.Scalar.Scattering.AnnularFrame
