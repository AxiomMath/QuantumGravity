import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedFlow

/-! The undivided projected forcing uses the same Fourier product as the
weighted reduced equations. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped Convolution ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
set_option maxHeartbeats 1500000

local instance cylinderCompressedReadoutSFinite : SFinite phaseFrequencyMeasure := by unfold phaseFrequencyMeasure; infer_instance
local instance cylinderCompressedReadoutAddRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by unfold phaseFrequencyMeasure; infer_instance

private theorem cylinder_ae_of_mode {f g : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hg : ∀ l, Measurable (g l))
    (h : ∀ l, f l =ᵐ[volume] g l) :
    (fun p : PhaseFrequency => f p.1 p.2) =ᵐ[phaseFrequencyMeasure] (fun p => g p.1 p.2) :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_from_prod_countable_right hf) (measurable_from_prod_countable_right hg))).mpr
    (Measure.ae_count_iff.mpr h)

theorem accelerationToCylinder_ae (s : ℕ) (v : RateSource) :
    ⇑(accelerationToCylinder s v) =ᵐ[phaseFrequencyMeasure]
      fun p => intersectionDensity s v p.1 p.2 := by
  exact (sourceToCylinder_ae s v.val.2).trans
    (cylinder_ae_of_mode (sourceDensity_measurable s v.val.2) (intersectionDensity_measurable s v)
      (fun l => (intersectionDensity_eq_second s v l).symm))

private theorem multiplyCoefficient_density (s : ℕ) (a : HarmonicLp 1) (v : RateSource) (l : ℤ) :
    intersectionDensity s (multiplyCoefficient s a v) l =ᵐ[volume]
      normalizedModeProduct (sourceDensity s a) (intersectionDensity s v) l :=
  intersectionDensity_mixedSourceProductCLM s (normalizedModeYoung_L2 s) (diagonalSourceCLM a) v l

theorem accelerationToCylinder_multiplyCoefficient (s : ℕ) (a : HarmonicLp 1) (v : RateSource) :
    accelerationToCylinder s (multiplyCoefficient s a v) =
      cylinderConvolution (normalizedCylinderCoefficient s a) (accelerationToCylinder s v) := by
  let f (l : ℤ) (k : Space3) := (auxFourierNormalization : ℂ) * sourceDensity s a l k
  let g := intersectionDensity s v
  have hf (l : ℤ) : Measurable (f l) := measurable_const.mul (sourceDensity_measurable s a l)
  have hg (l : ℤ) : Measurable (g l) := intersectionDensity_measurable s v l
  have hA := normalizedCylinderCoefficient_ae s a
  have hV := accelerationToCylinder_ae s v
  have hsplit := cylinderConvolutionRaw_ae_modeProduct (f := f) (g := g)
    (measurable_from_prod_countable_right hf) (measurable_from_prod_countable_right hg)
    ((Lp.memLp (normalizedCylinderCoefficient s a)).ae_eq hA)
    ((Lp.memLp (accelerationToCylinder s v)).ae_eq hV)
  have hraw : cylinderConvolutionRaw (normalizedCylinderCoefficient s a) (accelerationToCylinder s v) =
      cylinderConvolutionRaw (fun p : PhaseFrequency => f p.1 p.2) (fun p => g p.1 p.2) :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hA hV
  have hnorm (l : ℤ) (k : Space3) :
      normalizedModeProduct (sourceDensity s a) g l k = modeProduct f g l k := by
    change (auxFourierNormalization : ℂ) * (∑' m : ℤ,
      ∫ y : Space3, sourceDensity s a m y * g (l - m) (k - y)) =
        ∑' m : ℤ, ∫ y : Space3, ((auxFourierNormalization : ℂ) * sourceDensity s a m y) *
          g (l - m) (k - y)
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => (mul_assoc _ _ _).symm)
  have h₁ : (fun p : PhaseFrequency => intersectionDensity s (multiplyCoefficient s a v) p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      (fun p => normalizedModeProduct (sourceDensity s a) g p.1 p.2) :=
    cylinder_ae_of_mode (intersectionDensity_measurable s (multiplyCoefficient s a v))
      (normalizedModeProduct_measurable (sourceDensity_measurable s a) hg)
      (multiplyCoefficient_density s a v)
  have h₂ : (fun p : PhaseFrequency => normalizedModeProduct (sourceDensity s a) g p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw (fun p => f p.1 p.2) (fun p => g p.1 p.2) := by
    filter_upwards [hsplit] with p hp
    exact (hnorm p.1 p.2).trans hp.symm
  have h₃ : ⇑(cylinderConvolution (normalizedCylinderCoefficient s a) (accelerationToCylinder s v)) =ᵐ[phaseFrequencyMeasure]
      cylinderConvolutionRaw (fun p => f p.1 p.2) (fun p => g p.1 p.2) := by
    filter_upwards [cylinderConvolution_ae (normalizedCylinderCoefficient s a) (accelerationToCylinder s v)]
      with p hp
    exact hp.trans (congrFun hraw p)
  apply Lp.ext
  filter_upwards [accelerationToCylinder_ae s (multiplyCoefficient s a v), h₁, h₂, h₃]
    with p hp hp₁ hp₂ hp₃
  exact hp.trans (hp₁.trans (hp₂.trans hp₃.symm))

/-- The original time coefficient multiplies the undivided harmonic
source before the projection, with the same Fourier normalization. -/
theorem cylinderBeforeDivision_eq_source {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent) :
    let f := cylinderReducedAcceleration P s n Q a u j
    let m := (sourceTaylorExpansion s (coordinateTaylorCoefficient M.series)).sum
      (configurationSources s n a u)
    cylinderBeforeDivision P M s n Q a u j =
      accelerationToCylinder s (f + multiplyCoefficient s m f) := by
  dsimp only [cylinderBeforeDivision, cylinderMassSource]
  rw [map_add, accelerationToCylinder_multiplyCoefficient]

end QG.Scalar.Geometry.AuxiliaryPrice
