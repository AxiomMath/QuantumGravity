import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceIntersection

/-! Weighted convolution maps on intersection source spaces. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical
set_option maxHeartbeats 1100000

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

theorem normalizedModeProduct_congr_ae {f f' g g' : ModeDensity}
    (hf : ∀ l, f l =ᵐ[volume] f' l) (hg : ∀ l, g l =ᵐ[volume] g' l) :
    normalizedModeProduct f g = normalizedModeProduct f' g' := by
  funext l k
  unfold normalizedModeProduct modeProduct
  congr 1
  apply tsum_congr
  intro m
  exact congrFun (convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (hf m) (hg (l - m))) k

omit [Fact (1 ≤ r)] in
private theorem mixed_bound (s : ℕ) (hYoung : ModeYoungBound s p q r)
    (f : SourceIntersection p) (g : SourceIntersection q) :
    let m := normalizedModeProduct (intersectionDensity s f) (intersectionDensity s g)
    max (modeSourceNorm s 1 m) (modeSourceNorm s r m) ≤ normalizedProductConstant s * (‖f‖ₑ * ‖g‖ₑ) := by
  intro m
  apply max_le
  · exact (normalizedModeYoung_L1 s (intersectionDensity_measurable s f)
      (intersectionDensity_measurable s g)).trans
      (mul_le_mul_right (mul_le_mul' (modeSourceNorm_intersectionDensity_le_one s f)
        (modeSourceNorm_intersectionDensity_le_one s g)) _)
  · exact (hYoung (intersectionDensity_measurable s f) (intersectionDensity_measurable s g)).trans
      (mul_le_mul_right (mul_le_mul' (modeSourceNorm_intersectionDensity_le_second s f)
        (modeSourceNorm_intersectionDensity_le_second s g)) _)

private theorem mixed_bound_finite (s : ℕ) (f : SourceIntersection p) (g : SourceIntersection q) :
    normalizedProductConstant s * (‖f‖ₑ * ‖g‖ₑ) < ∞ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)

private def mixedProduct (s : ℕ) (hYoung : ModeYoungBound s p q r)
    (f : SourceIntersection p) (g : SourceIntersection q) : SourceIntersection r :=
  sourceIntersectionOfMode ((le_max_left _ _).trans_lt ((mixed_bound s hYoung f g).trans_lt
    (mixed_bound_finite s f g))) ((le_max_right _ _).trans_lt ((mixed_bound s hYoung f g).trans_lt
    (mixed_bound_finite s f g)))

private theorem mixedProduct_density (s : ℕ) (hYoung : ModeYoungBound s p q r)
    (f : SourceIntersection p) (g : SourceIntersection q) (l : ℤ) :
    intersectionDensity s (mixedProduct s hYoung f g) l =ᵐ[volume]
      normalizedModeProduct (intersectionDensity s f) (intersectionDensity s g) l :=
  intersectionDensity_sourceIntersectionOfMode _ _ l

private theorem mixedProduct_fst (s : ℕ) (hYoung : ModeYoungBound s p q r)
    (f : SourceIntersection p) (g : SourceIntersection q) :
    (mixedProduct s hYoung f g).val.1 = sourceProductCLM s f.val.1 g.val.1 :=
  source_eq_of_density_ae fun l => (mixedProduct_density s hYoung f g l).trans
    (sourceDensity_sourceProductCLM s f.val.1 g.val.1 l).symm

private def mixedProductLinear (s : ℕ) (hYoung : ModeYoungBound s p q r) :
    SourceIntersection p →ₗ[ℂ] SourceIntersection q →ₗ[ℂ] SourceIntersection r := by
  refine LinearMap.mk₂ ℂ (mixedProduct s hYoung) ?_ ?_ ?_ ?_
  · intro f f' g
    apply sourceIntersection_eq_of_first
    change (mixedProduct s hYoung (f + f') g).val.1 =
      (mixedProduct s hYoung f g).val.1 + (mixedProduct s hYoung f' g).val.1
    simp only [mixedProduct_fst]
    change sourceProductCLM s (f.val.1 + f'.val.1) g.val.1 = _
    simp
  · intro a f g
    apply sourceIntersection_eq_of_first
    change (mixedProduct s hYoung (a • f) g).val.1 = a • (mixedProduct s hYoung f g).val.1
    simp only [mixedProduct_fst]
    change sourceProductCLM s (a • f.val.1) g.val.1 = _
    simp
  · intro f g g'
    apply sourceIntersection_eq_of_first
    change (mixedProduct s hYoung f (g + g')).val.1 =
      (mixedProduct s hYoung f g).val.1 + (mixedProduct s hYoung f g').val.1
    simp only [mixedProduct_fst]
    change sourceProductCLM s f.val.1 (g.val.1 + g'.val.1) = _
    simp
  · intro a f g
    apply sourceIntersection_eq_of_first
    change (mixedProduct s hYoung f (a • g)).val.1 = a • (mixedProduct s hYoung f g).val.1
    simp only [mixedProduct_fst]
    change sourceProductCLM s f.val.1 (a • g.val.1) = _
    simp

/-- Convolution preserves the common density and the integrability given
by the two supplied Young bounds. -/
def mixedSourceProductCLM (s : ℕ) (hYoung : ModeYoungBound s p q r) :
    SourceIntersection p →L[ℂ] SourceIntersection q →L[ℂ] SourceIntersection r :=
  (mixedProductLinear s hYoung).mkContinuous₂ (normalizedProductConstant s).toReal (by
    intro f g
    change ‖mixedProduct s hYoung f g‖ ≤ _
    rw [← toReal_enorm (x := mixedProduct s hYoung f g)]
    refine (ENNReal.toReal_mono (mixed_bound_finite s f g).ne ?_).trans_eq ?_
    · exact (enorm_sourceIntersectionOfMode _ _).trans_le (mixed_bound s hYoung f g)
    · simp only [ENNReal.toReal_mul, toReal_enorm, mul_assoc])

theorem intersectionDensity_mixedSourceProductCLM (s : ℕ) (hYoung : ModeYoungBound s p q r)
    (f : SourceIntersection p) (g : SourceIntersection q) (l : ℤ) :
    intersectionDensity s (mixedSourceProductCLM s hYoung f g) l =ᵐ[volume]
      normalizedModeProduct (intersectionDensity s f) (intersectionDensity s g) l :=
  mixedProduct_density s hYoung f g l

end QG.Scalar.Geometry.AuxiliaryPrice
