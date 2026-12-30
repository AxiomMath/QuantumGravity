import QG.Scalar.Fields.Slices.CompactSectionSmooth
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import QG.Scalar.Geometry.Dirichlet.FieldInput

/-! Bounded integral loads of jointly smooth coefficients supported in
a common compact spatial set. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Fields
open ScalarModel

private abbrev SpatialValue := Space3 →ᵇ ℝ

private def sectionMeasure (K : Set Space3) : Measure K :=
  Measure.comap Subtype.val volume

private theorem sectionMeasure_univ {K : Set Space3} (hK : IsCompact K) :
    sectionMeasure K univ = volume K := by
  rw [sectionMeasure, (MeasurableEmbedding.subtype_coe hK.measurableSet).comap_apply,
    image_univ, Subtype.range_val]

private theorem sectionMeasure_finite {K : Set Space3} (hK : IsCompact K) :
    IsFiniteMeasure (sectionMeasure K) :=
  ⟨(sectionMeasure_univ hK).trans_lt hK.measure_lt_top⟩

private theorem compactCoefficient_norm {K : Set Space3} [CompactSpace K]
    (q : C(K,ℝ)) (f : SpatialValue) (r : K) :
    ‖q r * f (r : Space3)‖ ≤ ‖q‖ * ‖f‖ := by
  rw [norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm q r) (f.norm_coe_le_norm r)
    (norm_nonneg _) (norm_nonneg _)

private theorem compactCoefficient_integrable {K : Set Space3} [CompactSpace K]
    (hK : IsCompact K) (q : C(K,ℝ)) (f : SpatialValue) :
    Integrable (fun r : K => q r * f (r : Space3)) (sectionMeasure K) := by
  let := sectionMeasure_finite hK
  exact Integrable.of_bound
    (q.continuous.mul (f.continuous.comp continuous_subtype_val)).aestronglyMeasurable
    (‖q‖ * ‖f‖) (ae_of_all _ (compactCoefficient_norm q f))

private theorem compactCoefficient_integral_norm {K : Set Space3} [CompactSpace K]
    (hK : IsCompact K) (q : C(K,ℝ)) (f : SpatialValue) :
    ‖∫ r : K, q r * f (r : Space3) ∂sectionMeasure K‖ ≤
      ‖q‖ * ‖f‖ * (volume K).toReal := by
  let := sectionMeasure_finite hK
  have h := norm_integral_le_of_norm_le_const (μ := sectionMeasure K)
    (ae_of_all _ (compactCoefficient_norm q f))
  simpa only [Measure.real, sectionMeasure_univ hK] using h

private def compactValueLoad {K : Set Space3} [CompactSpace K] (hK : IsCompact K)
    (q : C(K,ℝ)) : SpatialValue →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ r : K, q r * f (r : Space3) ∂sectionMeasure K
      map_add' := fun f g => by
        simp only [BoundedContinuousFunction.add_apply, mul_add]
        exact integral_add (compactCoefficient_integrable hK q f)
          (compactCoefficient_integrable hK q g)
      map_smul' := fun a f => by
        simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]
        congr 1
        funext r
        ring }
    (‖q‖ * (volume K).toReal) (fun f => (compactCoefficient_integral_norm hK q f).trans_eq (by ring))

/-- The integral against a spatial coefficient is continuous linear in
that coefficient when its support stays in the fixed compact set. -/
def compactCoefficientLoad {K : Set Space3} [CompactSpace K] (hK : IsCompact K) :
    C(K,ℝ) →L[ℝ] (SpatialValue →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := compactValueLoad hK
      map_add' := fun q v => by
        ext f
        change (∫ r : K, (q + v) r * f (r : Space3) ∂sectionMeasure K) = _
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (compactCoefficient_integrable hK q f)
          (compactCoefficient_integrable hK v f)
      map_smul' := fun a q => by
        ext f
        change (∫ r : K, (a • q) r * f (r : Space3) ∂sectionMeasure K) =
          a * ∫ r : K, q r * f (r : Space3) ∂sectionMeasure K
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] }
    (volume K).toReal (fun q => by
      rw [mul_comm]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f =>
        (compactCoefficient_integral_norm hK q f).trans_eq (by ring)))

/-- The compact coefficient load agrees with the whole-space load for a
continuous coefficient supported on the chosen compact set. -/
theorem compactCoefficientLoad_eq_integral {P : Type} [NormedAddCommGroup P]
    {K : Set Space3} [CompactSpace K] (hK : IsCompact K)
    {w : P × Space3 → ℝ} (hw : Continuous w) (p : P)
    (hz : ∀ r ∉ K, w (p,r) = 0) (f : SpatialValue) :
    compactCoefficientLoad hK (compactSection (K := K) w hw p) f = ∫ r, w (p,r) * f r := by
  change (∫ r : K, w (p,r) * f (r : Space3) ∂sectionMeasure K) = ∫ r, w (p,r) * f r
  rw [show (∫ r : K, w (p,r) * f (r : Space3) ∂sectionMeasure K) =
    ∫ r in K, w (p,r) * f r from integral_subtype_comap (μ := volume) hK.measurableSet
      (fun r : Space3 => w (p,r) * f r)]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by rw [hz r hr, zero_mul])

/-- Jointly smooth compact coefficients give smooth families of exact
bounded load operators. -/
theorem contDiff_compactCoefficientLoad {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {K : Set Space3} [CompactSpace K]
    (hK : IsCompact K) {w : P × Space3 → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun p => compactCoefficientLoad hK (compactSection (K := K) w hw.continuous p)) := by
  have hL : ContDiff ℝ ∞ (compactCoefficientLoad hK : C(K,ℝ) → (SpatialValue →L[ℝ] ℝ)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(K,ℝ)) (F := SpatialValue →L[ℝ] ℝ)
      (compactCoefficientLoad hK)
  exact hL.comp (contDiff_compactSection (K := K) hw)

end QG.Scalar.Fields
