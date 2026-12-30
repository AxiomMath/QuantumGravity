import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPointwiseSquare
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

/-! The conditional two-body angular measure assigns zero mass to each direction. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private softRest_identity norm_unitDirection_eq_one
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

theorem phaseTwo_singleton_zero (a : Angle) : phaseTwo {a} = 0 := by
  unfold phaseTwo solid
  rw [Measure.smul_apply, Measure.toSphere_apply' _ (measurableSet_singleton a),
    image_singleton]
  let L := Submodule.span ℝ ({a.val} : Set Space3)
  have ha₁ : ‖a.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using a.property
  have hL : L ≠ ⊤ := by
    have ha := norm_ne_zero_iff.mp (ha₁.trans_ne (by norm_num))
    have hdim : Module.finrank ℝ L = 1 := finrank_span_singleton ha
    intro h
    rw [h, finrank_top] at hdim
    norm_num [Space3, Axis, finrank_euclideanSpace] at hdim
  have hsub : Ioo (0 : ℝ) 1 • ({a.val} : Set Space3) ⊆ (L : Set Space3) := by
    rintro x ⟨s, hs, y, hy, rfl⟩
    exact L.smul_mem s (Submodule.subset_span hy)
  rw [measure_mono_null hsub (Measure.addHaar_submodule _ L hL), mul_zero]
  simp

/-- After an arbitrary rest-space isometry and the physical boost, a
positive-radius null direction has nonzero soft gap almost everywhere. -/
theorem ae_boosted_softGap_ne_zero {P : Four} (hP : P ∈ futureCone)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {k : Space3} (hk : k ≠ 0) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ a : Angle ∂phaseTwo,
      let v := boostTo P (nullVec (s • R a.val))
      v.1 - ⟪v.2, unitDirection k⟫_ℝ ≠ 0 := by
  let L := pairBoost P hP
  let w := momentumMap (inverseBoost L) k
  have hw : w ≠ 0 := by
    intro he
    exact hk (momentumMap_injective _ (he.trans (momentumMap_zero _).symm))
  have hnorm := norm_unitDirection_eq_one hw
  let a₀ : Angle := ⟨R.symm (unitDirection w), by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using hnorm⟩
  have hae : ∀ᵐ a : Angle ∂phaseTwo, a ≠ a₀ := by
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using phaseTwo_singleton_zero a₀
  filter_upwards [hae] with a ha
  dsimp only
  intro hgap
  have ha₁ : ‖R a.val‖ = 1 := by simpa only [LinearIsometryEquiv.norm_map,
    Metric.mem_sphere, dist_zero_right] using a.property
  have hnull : L.L (nullVec w) = nullVec k := by
    unfold w
    rw [← momentum_null (inverseBoost L)]
    exact L.L.apply_symm_apply _
  have ht := L.metric (nullVec (s • R a.val)) (nullVec w)
  rw [hnull] at ht
  have hzero := softRest_identity (L.L (nullVec (s • R a.val))) k
  change (L.L (nullVec (s • R a.val))).1 - ⟪(L.L (nullVec (s • R a.val))).2, unitDirection k⟫_ℝ = 0 at hgap
  rw [hgap, mul_zero, ht, neg_eq_zero] at hzero
  simp only [minkowski, nullVec, norm_smul, Real.norm_of_nonneg hs.le, ha₁, mul_one,
    real_inner_smul_left] at hzero
  have hinner : ⟪R a.val, w⟫_ℝ = ‖w‖ := by nlinarith only [hzero, hs]
  have hinner' : ⟪R a.val, unitDirection w⟫_ℝ = 1 := by
    rw [unitDirection, real_inner_smul_right, hinner, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hd : R a.val = unitDirection w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := norm_sub_sq_real (R a.val) (unitDirection w)
    rw [ha₁, hnorm, hinner'] at h
    nlinarith [norm_nonneg (R a.val - unitDirection w)]
  apply ha
  apply Subtype.ext
  change a.val = R.symm (unitDirection w)
  rw [← hd, R.symm_apply_apply]

end QG.Scalar.Scattering
