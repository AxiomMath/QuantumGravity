import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate

/-! A normalized energy-bin insertion of momentum and proper-frame coefficients. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel
open scoped ENNReal Classical

namespace QG.Scalar.Binding

/-- Momentum Lebesgue measure on the common recoil ball, times probability Haar. -/
def vacancyMomentumFrameReference (r : ℝ) : Measure (Space3 × VacancySO3) :=
  ((volume : Measure Space3).restrict (Metric.ball 0 r)).prod vacancySO3Haar

abbrev VacancyMomentumFrameL2 (r : ℝ) := Lp ℂ 2 (vacancyMomentumFrameReference r)

/-- The real value of the normalized constant profile on the energy bin. -/
def vacancyFrameEnergyAmplitude (U : Set ℝ) : ℝ :=
  (Real.sqrt (volume U).toReal)⁻¹

/-- The product wave, extended by zero off the bin and recoil ball. -/
def vacancyFrameEnergyWave (U : Set ℝ) (r : ℝ) (f : Space3 × VacancySO3 → ℂ) :
    VacancyFrameCoordinates → ℂ :=
  ((U ×ˢ Metric.ball 0 r) ×ˢ (univ : Set VacancySO3)).indicator
    (fun z => (vacancyFrameEnergyAmplitude U : ℂ) * f (z.1.2, z.2))

section Energy

variable {I U : Set ℝ} {r : ℝ}
variable (hU : MeasurableSet U) (hBound : Bornology.IsBounded U) (hPos : 0 < volume U)
variable (hRegion : U ×ˢ Metric.ball (0 : Space3) r ⊆ vacancyRegion I)

private abbrev frameEnergySupport (U : Set ℝ) (r : ℝ) : Set VacancyFrameCoordinates :=
  (U ×ˢ Metric.ball 0 r) ×ˢ univ

private abbrev frameMomentumProjection (z : VacancyFrameCoordinates) : Space3 × VacancySO3 :=
  (z.1.2, z.2)

private theorem frameMomentumProjection_measurable : Measurable frameMomentumProjection :=
  measurable_fst.snd.prodMk measurable_snd

include hU in
private theorem frameEnergySupport_measurable : MeasurableSet (frameEnergySupport U r) :=
  (hU.prod Metric.isOpen_ball.measurableSet).prod MeasurableSet.univ

include hU hRegion in
private theorem frameEnergyRestriction :
    (vacancyFrameReference I).restrict (frameEnergySupport U r) =
      (((volume : Measure ℝ).restrict U).prod ((volume : Measure Space3).restrict
        (Metric.ball 0 r))).prod vacancySO3Haar := by
  unfold vacancyFrameReference
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict (frameEnergySupport_measurable hU),
    inter_eq_left.mpr (Set.prod_mono hRegion subset_rfl),
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
    ← Measure.prod_restrict]

include hU hRegion in
private theorem frameEnergyProjection_preserving :
    MeasurePreserving frameMomentumProjection
      ((vacancyFrameReference I).restrict (frameEnergySupport U r))
      (volume U • vacancyMomentumFrameReference r) := by
  refine ⟨frameMomentumProjection_measurable, ?_⟩
  rw [frameEnergyRestriction hU hRegion]
  let μ := (volume : Measure ℝ).restrict U
  let ν := (volume : Measure Space3).restrict (Metric.ball (0 : Space3) r)
  have hAssoc := measurePreserving_prodAssoc μ ν vacancySO3Haar
  change Measure.map (Prod.snd ∘ (MeasurableEquiv.prodAssoc : VacancyFrameCoordinates ≃ᵐ ℝ × (Space3 × VacancySO3)))
    ((μ.prod ν).prod vacancySO3Haar) = _
  rw [← Measure.map_map measurable_snd hAssoc.measurable, hAssoc.map_eq, Measure.map_snd_prod]
  simp [μ, ν, vacancyMomentumFrameReference]

include hU hRegion in
private theorem frameEnergy_ae_mem (P : Space3 × VacancySO3 → Prop)
    (hP : ∀ᵐ y ∂vacancyMomentumFrameReference r, P y) :
    ∀ᵐ z ∂vacancyFrameReference I, z ∈ frameEnergySupport U r → P (frameMomentumProjection z) := by
  rw [← ae_restrict_iff' (frameEnergySupport_measurable hU)]
  apply (frameEnergyProjection_preserving hU hRegion).quasiMeasurePreserving.ae
  exact Measure.ae_smul_measure hP _

include hU hRegion in
private theorem vacancyFrameEnergyWave_congr {f g : Space3 × VacancySO3 → ℂ}
    (hfg : f =ᵐ[vacancyMomentumFrameReference r] g) :
    vacancyFrameEnergyWave U r f =ᵐ[vacancyFrameReference I] vacancyFrameEnergyWave U r g := by
  filter_upwards [frameEnergy_ae_mem hU hRegion (fun y => f y = g y) hfg] with z h
  by_cases hz : z ∈ frameEnergySupport U r
  · rw [vacancyFrameEnergyWave, vacancyFrameEnergyWave, indicator_of_mem hz, indicator_of_mem hz]
    exact congrArg ((vacancyFrameEnergyAmplitude U : ℂ) * ·) (h hz)
  · simp only [vacancyFrameEnergyWave, indicator_of_notMem hz]

include hBound hPos in
private theorem vacancyFrameEnergyAmplitude_cancel :
    ‖(vacancyFrameEnergyAmplitude U : ℂ)‖ₑ * volume U ^ (1 / 2 : ℝ) = 1 := by
  have hFinite : volume U ≠ ∞ := (hBound.measure_lt_top (μ := volume)).ne
  have hRoot : 0 < Real.sqrt (volume U).toReal :=
    Real.sqrt_pos.2 (ENNReal.toReal_pos hPos.ne' hFinite)
  have hPow : ENNReal.ofReal (Real.sqrt (volume U).toReal) = volume U ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      ENNReal.ofReal_toReal hFinite]
  rw [vacancyFrameEnergyAmplitude, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hRoot.le), ENNReal.ofReal_inv_of_pos hRoot, ← hPow]
  exact ENNReal.inv_mul_cancel (by simp [hRoot]) (by simp)

include hU hBound hPos hRegion in
private theorem vacancyFrameEnergyWave_eLpNorm (f : VacancyMomentumFrameL2 r) :
    eLpNorm (vacancyFrameEnergyWave U r f) 2 (vacancyFrameReference I) =
      eLpNorm f 2 (vacancyMomentumFrameReference r) := by
  let μ := (vacancyFrameReference I).restrict (frameEnergySupport U r)
  have hProj := frameEnergyProjection_preserving hU hRegion
  have hf : AEStronglyMeasurable (f : Space3 × VacancySO3 → ℂ)
      (Measure.map frameMomentumProjection μ) := by
    rw [hProj.map_eq]
    exact (Lp.aestronglyMeasurable f).smul_measure _
  unfold vacancyFrameEnergyWave
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (frameEnergySupport_measurable hU).nullMeasurableSet]
  change eLpNorm ((vacancyFrameEnergyAmplitude U : ℂ) • ((f : Space3 × VacancySO3 → ℂ) ∘
    frameMomentumProjection)) 2 μ = _
  rw [eLpNorm_const_smul _ _ _ _, ← eLpNorm_map_measure hf hProj.measurable.aemeasurable,
    hProj.map_eq, eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  rw [smul_eq_mul, ← mul_assoc]
  have hExp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp [one_div]
  rw [hExp, vacancyFrameEnergyAmplitude_cancel hBound hPos, one_mul]

include hU hBound hRegion in
private theorem vacancyFrameEnergyWave_memLp (f : VacancyMomentumFrameL2 r) :
    MemLp (vacancyFrameEnergyWave U r f) 2 (vacancyFrameReference I) := by
  unfold vacancyFrameEnergyWave
  rw [memLp_indicator_iff_restrict (frameEnergySupport_measurable hU).nullMeasurableSet]
  change MemLp ((vacancyFrameEnergyAmplitude U : ℂ) •
    ((f : Space3 × VacancySO3 → ℂ) ∘ frameMomentumProjection)) 2 _
  have h := ((Lp.memLp f).smul_measure (hBound.measure_lt_top (μ := volume)).ne).comp_measurePreserving
    (frameEnergyProjection_preserving hU hRegion)
  exact h.const_smul _

include hPos in
/-- Insert a momentum/frame coefficient into the bin with a constant real unit profile. -/
def vacancyFrameEnergyLift : VacancyMomentumFrameL2 r →ₗᵢ[ℂ] VacancyFrameL2 I where
  toFun f := (vacancyFrameEnergyWave_memLp hU hBound hRegion f).toLp (vacancyFrameEnergyWave U r f)
  norm_map' f := by
    change ‖(vacancyFrameEnergyWave_memLp hU hBound hRegion f).toLp (vacancyFrameEnergyWave U r f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, vacancyFrameEnergyWave_eLpNorm hU hBound hPos hRegion]
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion (f + g)),
      MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion f),
      MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion g),
      Lp.coeFn_add ((vacancyFrameEnergyWave_memLp hU hBound hRegion f).toLp _)
        ((vacancyFrameEnergyWave_memLp hU hBound hRegion g).toLp _),
      vacancyFrameEnergyWave_congr hU hRegion (Lp.coeFn_add f g)] with z hfg hf hg hAdd hRep
    rw [hfg, hAdd, Pi.add_apply, hf, hg, hRep]
    by_cases hz : z ∈ frameEnergySupport U r <;>
      simp [vacancyFrameEnergyWave, hz, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion (a • f)),
      MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion f),
      Lp.coeFn_smul a ((vacancyFrameEnergyWave_memLp hU hBound hRegion f).toLp _),
      vacancyFrameEnergyWave_congr hU hRegion (Lp.coeFn_smul a f)] with z haf hf hSmul hRep
    rw [RingHom.id_apply, haf, hSmul, Pi.smul_apply, hf, hRep]
    by_cases hz : z ∈ frameEnergySupport U r <;>
      simp [vacancyFrameEnergyWave, hz, smul_eq_mul, mul_left_comm]

/-- The insertion has the product-wave representative on the actual joint reference. -/
theorem vacancyFrameEnergyLift_ae (f : VacancyMomentumFrameL2 r) :
    vacancyFrameEnergyLift hU hBound hPos hRegion f =ᵐ[vacancyFrameReference I]
      vacancyFrameEnergyWave U r f :=
  MemLp.coeFn_toLp (vacancyFrameEnergyWave_memLp hU hBound hRegion f)

/-- The measurable momentum mask on the recoil-ball coefficient space. -/
def vacancyMomentumFrameCut {r : ℝ} {M : Set Space3} (hM : MeasurableSet M)
    (f : VacancyMomentumFrameL2 r) : VacancyMomentumFrameL2 r :=
  ((Lp.memLp f).indicator (measurable_fst hM).nullMeasurableSet).toLp
    ((Prod.fst ⁻¹' M).indicator f)

theorem vacancyMomentumFrameCut_ae {r : ℝ} {M : Set Space3} (hM : MeasurableSet M)
    (f : VacancyMomentumFrameL2 r) :
    vacancyMomentumFrameCut hM f =ᵐ[vacancyMomentumFrameReference r]
      (Prod.fst ⁻¹' M).indicator f :=
  MemLp.coeFn_toLp _

/-- Energy insertion preserves every measurable momentum mask exactly. -/
theorem vacancyFrameEnergyLift_momentumCut {M : Set Space3} (hM : MeasurableSet M)
    (f : VacancyMomentumFrameL2 r) :
    vacancyFrameEnergyLift hU hBound hPos hRegion (vacancyMomentumFrameCut hM f) =
      vacancyFrameCoefficientCut (measurable_snd hM)
        (vacancyFrameEnergyLift hU hBound hPos hRegion f) := by
  apply Lp.ext
  filter_upwards [vacancyFrameEnergyLift_ae hU hBound hPos hRegion (vacancyMomentumFrameCut hM f),
    vacancyFrameEnergyWave_congr hU hRegion (vacancyMomentumFrameCut_ae hM f),
    vacancyFrameCoefficientCut_ae (measurable_snd hM)
      (vacancyFrameEnergyLift hU hBound hPos hRegion f),
    vacancyFrameEnergyLift_ae hU hBound hPos hRegion f] with z hLiftCut hWaveCut hCut hLift
  rw [hLiftCut, hWaveCut, hCut]
  by_cases hz : z ∈ frameEnergySupport U r <;> by_cases hzM : z.1.2 ∈ M <;>
    simp [vacancyFrameEnergyWave, indicator_apply, hz, hzM, hLift]

/-- The inserted coefficient vanishes almost everywhere outside the assigned energy bin. -/
theorem vacancyFrameEnergyLift_vanishes (f : VacancyMomentumFrameL2 r) :
    ∀ᵐ z ∂vacancyFrameReference I, z.1.1 ∉ U →
      vacancyFrameEnergyLift hU hBound hPos hRegion f z = 0 := by
  filter_upwards [vacancyFrameEnergyLift_ae hU hBound hPos hRegion f] with z hz hout
  rw [hz, vacancyFrameEnergyWave, indicator_of_notMem]
  exact fun h => hout h.1.1

/-- The cut by the destination energy bin fixes the inserted coefficient. -/
theorem vacancyFrameEnergyLift_energyCut (f : VacancyMomentumFrameL2 r) :
    vacancyFrameCoefficientCut (measurable_fst hU)
      (vacancyFrameEnergyLift hU hBound hPos hRegion f) =
      vacancyFrameEnergyLift hU hBound hPos hRegion f := by
  apply Lp.ext
  filter_upwards [vacancyFrameCoefficientCut_ae (measurable_fst hU)
    (vacancyFrameEnergyLift hU hBound hPos hRegion f),
    vacancyFrameEnergyLift_vanishes hU hBound hPos hRegion f] with z hCut hZero
  rw [hCut]
  by_cases hz : z ∈ Prod.fst ⁻¹' (Prod.fst ⁻¹' U : Set VacancyTotals)
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz, hZero hz]

end Energy

open private vacancyFrameHaar_right_preserving vacancyFrameCoefficientMate_ae
  vacancyFrameReflection_reference_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate
open private vacancyFrameCoefficientRotation_ae vacancyFrameRotation_reference_preserving
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockRotation

private theorem vacancyMomentumFrameAction_preserving (r : ℝ) (L : Space3 ≃ₗᵢ[ℝ] Space3)
    (e : VacancySO3 ≃ᵐ VacancySO3) (he : MeasurePreserving e vacancySO3Haar vacancySO3Haar) :
    MeasurePreserving (L.toHomeomorph.toMeasurableEquiv.prodCongr e)
      (vacancyMomentumFrameReference r) (vacancyMomentumFrameReference r) := by
  have hPre : L ⁻¹' Metric.ball 0 r = Metric.ball 0 r := by
    ext p
    simp [Metric.mem_ball, dist_zero_right]
  have hBall : MeasurableSet (Metric.ball (0 : Space3) r) := Metric.isOpen_ball.measurableSet
  have hL := L.measurePreserving.restrict_preimage hBall
  rw [hPre] at hL
  exact hL.prod he

/-- Simultaneous rotation of physical momentum and the proper frame. -/
def vacancyMomentumFrameRotation (R : VacancyRotation) :
    (Space3 × VacancySO3) ≃ᵐ (Space3 × VacancySO3) :=
  R.val.toHomeomorph.toMeasurableEquiv.prodCongr
    (MeasurableEquiv.mulLeft (vacancySpatialRotationMatrix R))

private theorem vacancyMomentumFrameRotation_preserving (r : ℝ) (R : VacancyRotation) :
    MeasurePreserving (vacancyMomentumFrameRotation R)
      (vacancyMomentumFrameReference r) (vacancyMomentumFrameReference r) :=
  vacancyMomentumFrameAction_preserving r R.val _
    (measurePreserving_mul_left vacancySO3Haar (vacancySpatialRotationMatrix R))

/-- The recoil-ball coefficient rotation is inverse pullback. -/
def vacancyMomentumFrameCoefficientRotation {r : ℝ} (R : VacancyRotation) :
    VacancyMomentumFrameL2 r →ₗᵢ[ℂ] VacancyMomentumFrameL2 r :=
  Lp.compMeasurePreservingₗᵢ ℂ (vacancyMomentumFrameRotation R).symm
    (vacancyMomentumFrameRotation_preserving r R).symm

theorem vacancyMomentumFrameCoefficientRotation_ae {r : ℝ} (R : VacancyRotation)
    (f : VacancyMomentumFrameL2 r) :
    vacancyMomentumFrameCoefficientRotation R f =ᵐ[vacancyMomentumFrameReference r]
      f ∘ (vacancyMomentumFrameRotation R).symm :=
  Lp.coeFn_compMeasurePreserving f _

/-- Momentum reversal and the right half-turn on the proper frame. -/
def vacancyMomentumFrameReflection : (Space3 × VacancySO3) ≃ᵐ (Space3 × VacancySO3) :=
  (LinearIsometryEquiv.neg ℝ (E := Space3)).toHomeomorph.toMeasurableEquiv.prodCongr
    (MeasurableEquiv.mulRight vacancyFrameHalfTurn)

private theorem vacancyMomentumFrameReflection_preserving (r : ℝ) :
    MeasurePreserving vacancyMomentumFrameReflection
      (vacancyMomentumFrameReference r) (vacancyMomentumFrameReference r) :=
  vacancyMomentumFrameAction_preserving r (LinearIsometryEquiv.neg ℝ (E := Space3)) _
    (vacancyFrameHaar_right_preserving vacancyFrameHalfTurn)

/-- The recoil-ball mate conjugates after inverse reflection. -/
def vacancyMomentumFrameCoefficientMate {r : ℝ} (f : VacancyMomentumFrameL2 r) :
    VacancyMomentumFrameL2 r :=
  (((Lp.memLp f).comp_measurePreserving (vacancyMomentumFrameReflection_preserving r).symm).star).toLp
    (star (f ∘ vacancyMomentumFrameReflection.symm))

theorem vacancyMomentumFrameCoefficientMate_ae {r : ℝ} (f : VacancyMomentumFrameL2 r) :
    vacancyMomentumFrameCoefficientMate f =ᵐ[vacancyMomentumFrameReference r]
      star (f ∘ vacancyMomentumFrameReflection.symm) :=
  MemLp.coeFn_toLp _

private theorem vacancyFrameEnergyWave_comp (U : Set ℝ) (r : ℝ)
    (L : Space3 ≃ₗᵢ[ℝ] Space3) (e : VacancySO3 ≃ᵐ VacancySO3)
    (f : Space3 × VacancySO3 → ℂ) (z : VacancyFrameCoordinates) :
    vacancyFrameEnergyWave U r (fun y => f (L y.1, e y.2)) z =
      vacancyFrameEnergyWave U r f ((z.1.1, L z.1.2), e z.2) := by
  have hs : ((z.1.1, L z.1.2), e z.2) ∈ frameEnergySupport U r ↔
      z ∈ frameEnergySupport U r := by
    simp [frameEnergySupport, Metric.mem_ball, dist_zero_right]
  by_cases hz : z ∈ frameEnergySupport U r
  · rw [vacancyFrameEnergyWave, vacancyFrameEnergyWave, indicator_of_mem hz, indicator_of_mem (hs.mpr hz)]
  · rw [vacancyFrameEnergyWave, vacancyFrameEnergyWave, indicator_of_notMem hz,
      indicator_of_notMem (fun h => hz (hs.mp h))]

private theorem vacancyFrameEnergyWave_star (U : Set ℝ) (r : ℝ)
    (f : Space3 × VacancySO3 → ℂ) (z : VacancyFrameCoordinates) :
    vacancyFrameEnergyWave U r (star f) z = star (vacancyFrameEnergyWave U r f z) := by
  by_cases hz : z ∈ frameEnergySupport U r
  · rw [vacancyFrameEnergyWave, vacancyFrameEnergyWave, indicator_of_mem hz, indicator_of_mem hz,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  · simp [vacancyFrameEnergyWave, hz]

section Covariance

variable {I U : Set ℝ} {r : ℝ}
variable (hI : MeasurableSet I) (hU : MeasurableSet U) (hBound : Bornology.IsBounded U)
variable (hPos : 0 < volume U) (hRegion : U ×ˢ Metric.ball (0 : Space3) r ⊆ vacancyRegion I)

/-- Energy insertion intertwines physical rotation on the pullback coefficients. -/
theorem vacancyFrameEnergyLift_rotation (R : VacancyRotation) (f : VacancyMomentumFrameL2 r) :
    vacancyFrameEnergyLift hU hBound hPos hRegion (vacancyMomentumFrameCoefficientRotation R f) =
      vacancyFrameCoefficientRotation hI R (vacancyFrameEnergyLift hU hBound hPos hRegion f) := by
  let g := vacancyFrameEnergyLift hU hBound hPos hRegion f
  let e := vacancyFrameRotation R
  have hrep := (vacancyFrameRotation_reference_preserving I hI R).symm.quasiMeasurePreserving.ae
    (vacancyFrameEnergyLift_ae hU hBound hPos hRegion f)
  apply Lp.ext
  filter_upwards [vacancyFrameEnergyLift_ae hU hBound hPos hRegion (vacancyMomentumFrameCoefficientRotation R f),
    vacancyFrameEnergyWave_congr hU hRegion (vacancyMomentumFrameCoefficientRotation_ae R f),
    vacancyFrameCoefficientRotation_ae hI R g, hrep] with z hLiftRot hWaveRot hRot hWave
  change g (e.symm z) = vacancyFrameEnergyWave U r f (e.symm z) at hWave
  rw [hLiftRot, hWaveRot, hRot, Function.comp_apply, hWave]
  exact vacancyFrameEnergyWave_comp U r R.val.symm
    (MeasurableEquiv.mulLeft (vacancySpatialRotationMatrix R)).symm f z

/-- The real energy profile intertwines the reflected, conjugate-linear mate. -/
theorem vacancyFrameEnergyLift_mate (f : VacancyMomentumFrameL2 r) :
    vacancyFrameEnergyLift hU hBound hPos hRegion (vacancyMomentumFrameCoefficientMate f) =
      vacancyFrameCoefficientMate hI (vacancyFrameEnergyLift hU hBound hPos hRegion f) := by
  let g := vacancyFrameEnergyLift hU hBound hPos hRegion f
  have hrep := (vacancyFrameReflection_reference_preserving I hI).symm.quasiMeasurePreserving.ae
    (vacancyFrameEnergyLift_ae hU hBound hPos hRegion f)
  apply Lp.ext
  filter_upwards [vacancyFrameEnergyLift_ae hU hBound hPos hRegion (vacancyMomentumFrameCoefficientMate f),
    vacancyFrameEnergyWave_congr hU hRegion (vacancyMomentumFrameCoefficientMate_ae f),
    vacancyFrameCoefficientMate_ae hI g, hrep] with z hLiftMate hWaveMate hMate hWave
  change g (vacancyFrameReflection.symm z) =
    vacancyFrameEnergyWave U r f (vacancyFrameReflection.symm z) at hWave
  rw [hLiftMate, hWaveMate, hMate, vacancyFrameEnergyWave_star]
  change star (vacancyFrameEnergyWave U r (f ∘ vacancyMomentumFrameReflection.symm) z) =
    star (g (vacancyFrameReflection.symm z))
  rw [hWave]
  exact congrArg star (vacancyFrameEnergyWave_comp U r
    (LinearIsometryEquiv.neg ℝ (E := Space3)).symm
    (MeasurableEquiv.mulRight vacancyFrameHalfTurn).symm f z)

end Covariance

end QG.Scalar.Binding
