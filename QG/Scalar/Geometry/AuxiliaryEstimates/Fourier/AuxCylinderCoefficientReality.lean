import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeReality
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTaylorSmooth

/-! Fourier reality gives the self-adjoint multiplier required by the
cylindrical matrix energy. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem modeConjugateSymmetric_congr {f g : ModeDensity}
    (he : ∀ l, f l =ᵐ[volume] g l) (hg : ModeConjugateSymmetric g) :
    ModeConjugateSymmetric f := by
  intro l
  have hneg := (volume : Measure Space3).measurePreserving_neg
  filter_upwards [he l, hneg.quasiMeasurePreserving.ae (he (-l)), hg l] with k hk hk' hr
  change f (-l) (-k) = g (-l) (-k) at hk'
  rw [hk', hr, hk]

theorem normalizedCylinderCoefficient_conjugateSymmetric (s : ℕ) (a : HarmonicLp 1)
    (ha : ModeConjugateSymmetric (sourceDensity s a)) :
    (fun p => normalizedCylinderCoefficient s a (-p)) =ᵐ[phaseFrequencyMeasure]
      fun p => conj (normalizedCylinderCoefficient s a p) := by
  let f (p : PhaseFrequency) := (auxFourierNormalization : ℂ) * sourceDensity s a p.1 p.2
  have hf : Measurable f := measurable_from_prod_countable_right fun l =>
    measurable_const.mul (sourceDensity_measurable s a l)
  have he : ⇑(normalizedCylinderCoefficient s a) =ᵐ[phaseFrequencyMeasure] f :=
    normalizedCylinderCoefficient_ae s a
  have hneg : MeasurePreserving (fun p : PhaseFrequency => -p) phaseFrequencyMeasure
      phaseFrequencyMeasure := by
    let h := ((Measure.count : Measure ℤ).measurePreserving_neg).prod
      ((volume : Measure Space3).measurePreserving_neg)
    have hmap : Prod.map Neg.neg Neg.neg = fun p : PhaseFrequency => -p := by
      funext p
      cases p
      rfl
    simpa only [phaseFrequencyMeasure, hmap] using h
  have hreal : (fun p => f (-p)) =ᵐ[phaseFrequencyMeasure] fun p => conj (f p) := by
    rw [phaseFrequencyMeasure]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hf.comp measurable_neg)
      (Complex.continuous_conj.measurable.comp hf))).mpr
    apply Measure.ae_count_iff.mpr
    exact modeRealScale_reality ha auxFourierNormalization
  filter_upwards [hneg.quasiMeasurePreserving.ae he, he, hreal] with p hp hq hr
  change normalizedCylinderCoefficient s a (-p) = f (-p) at hp
  rw [hp, hq, hr]

/-- Every analytic real coefficient tail constructed from a conjugate
symmetric harmonic configuration acts self-adjointly in cylinder L². -/
theorem cylinderConvolution_normalizedTaylor_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℕ) (P : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hrP : (r : ℝ≥0∞) < P.radius) (a : ι → HarmonicLp 1)
    (ha : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * ‖a‖ₑ) < (r : ℝ≥0∞))
    (hreal : ∀ i, ModeConjugateSymmetric (sourceDensity s (a i))) (u v : CylinderL2) :
    let A := normalizedCylinderCoefficient s
      ((sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum a)
    ⟪cylinderConvolution A u, v⟫_ℂ = ⟪u, cylinderConvolution A v⟫_ℂ := by
  apply cylinderConvolution_inner _ (normalizedCylinderCoefficient_conjugateSymmetric s _ ?_)
  exact modeConjugateSymmetric_congr (sourceTaylorSum_smooth_and_density s P a hr hrP ha).2
    (modeTaylorSeries_reality _ hreal)

end QG.Scalar.Geometry.AuxiliaryPrice
