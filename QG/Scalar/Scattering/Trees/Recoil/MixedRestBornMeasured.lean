import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornLimit
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The ordered Cartesian count measures and the relative-cosine normalization. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel MeasureTheory Set
open scoped InnerProductSpace ENNReal

open private mixedRestBorn_bound measurable_mixedRestBornKernel
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private def groupSpins : (AngularIndex × AngularIndex) ≃ᵐ (Angle × Angle) × (Hel × Hel) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl Angle).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Hel)).trans
          MeasurableEquiv.prodAssoc))) |>.trans MeasurableEquiv.prodAssoc.symm

private theorem measurePreserving_groupSpins :
    MeasurePreserving groupSpins (angularPhase.prod angularPhase)
      ((phaseTwo.prod phaseTwo).prod ((Measure.count : Measure Hel).prod Measure.count)) := by
  let κ : Measure Hel := Measure.count
  have hs : MeasurePreserving (MeasurableEquiv.prodComm : Hel × Angle ≃ᵐ Angle × Hel)
      (κ.prod phaseTwo) (phaseTwo.prod κ) := Measure.measurePreserving_swap
  have hs' : MeasurePreserving
      ((MeasurableEquiv.prodComm : Hel × Angle ≃ᵐ Angle × Hel).prodCongr
        (MeasurableEquiv.refl Hel))
      ((κ.prod phaseTwo).prod κ) ((phaseTwo.prod κ).prod κ) := hs.prod (MeasurePreserving.id κ)
  exact ((measurePreserving_prodAssoc phaseTwo κ (phaseTwo.prod κ)).trans
    ((MeasurePreserving.id phaseTwo).prod
      (((measurePreserving_prodAssoc κ phaseTwo κ).symm.trans
        hs').trans
          (measurePreserving_prodAssoc phaseTwo κ κ)))).trans
    (measurePreserving_prodAssoc phaseTwo phaseTwo (κ.prod κ)).symm

def mixedRestRelativeCosine (z : Angle × Angle) : ℝ := ⟪z.2.val, z.1.val⟫_ℝ

private def spinIntegrand (A : CollisionData) (c : Constants)
    (z : (Angle × Angle) × (Hel × Hel)) : ℝ :=
  A.bump (mixedRestRelativeCosine z.1) *
    ‖(1 - ⟪z.1.1.val, z.1.2.val⟫_ℝ) •
      mixedRestBornKernel c z.1.1 z.1.2 z.2.1 z.2.2‖ ^ 2

private theorem spinIntegrand_integrable (A : CollisionData) (c : Constants) :
    Integrable (spinIntegrand A c)
      ((phaseTwo.prod phaseTwo).prod ((Measure.count : Measure Hel).prod Measure.count)) := by
  have hb := (A.adjustment.1 0).1.continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  obtain ⟨C, hC, hnorm⟩ := mixedRestBorn_bound c
  refine Integrable.of_bound ?_ (B * C ^ 2) (ae_of_all _ fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    apply measurable_from_prod_countable_left
    intro s
    have hm := measurable_mixedRestBornKernel c s.1 s.2
    have hcos : Measurable (fun z : Angle × Angle => ⟪z.1.val, z.2.val⟫_ℝ) := by fun_prop
    have hb' : Measurable (fun z : Angle × Angle => A.bump (mixedRestRelativeCosine z)) :=
      hb.measurable.comp (by unfold mixedRestRelativeCosine; fun_prop)
    exact hb'.mul (((measurable_const.sub hcos).smul hm).norm.pow_const 2)
  · let v := z.1.1
    let u := z.1.2
    have hc : mixedRestRelativeCosine z.1 ∈ Icc (-1 : ℝ) 1 := abs_le.mp (angle_fraction u v).1
    have hW := (angularWeight_bounds v u).1
    have hK : ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u z.2.1 z.2.2‖ ≤ C := by
      rw [norm_smul, Real.norm_of_nonneg hW]
      exact hnorm v u z.2.1 z.2.2
    rw [spinIntegrand, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (hB _ hc) (pow_le_pow_left₀ (norm_nonneg _) hK 2)
      (sq_nonneg _) ((norm_nonneg _).trans (hB _ hc))

/-- Sum the two ordered Cartesian spin counts using the physical two-body
phase measures. The sole pointwise premise is the weighted tree spin sum on
regular pairs. -/
theorem mixedRestBorn_pairing_of_spin_sum (A : CollisionData) (c : Constants)
    (hspin : ∀ (v u : Angle), -1 < ⟪u.val, v.val⟫_ℝ → ⟪u.val, v.val⟫_ℝ < 1 →
      (∑ i, ∑ j, ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j‖ ^ 2) =
        128 * Real.pi ^ 2 * (1 + ⟪u.val, v.val⟫_ℝ) ^ 2) :
    2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re =
      2 * ∫ z : Angle × Angle, A.bump (mixedRestRelativeCosine z) *
        (128 * Real.pi ^ 2 * (1 + mixedRestRelativeCosine z)^2) ∂(phaseTwo.prod phaseTwo) := by
  rw [mixedRestBorn_pairing_eq_integral]
  congr 1
  change (∫ z, spinIntegrand A c (groupSpins z) ∂(angularPhase.prod angularPhase)) = _
  rw [measurePreserving_groupSpins.integral_comp', integral_prod _ (spinIntegrand_integrable A c)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have hk (i : Hel) : Integrable (fun j : Hel => spinIntegrand A c (z, (i,j)))
      (Measure.count : Measure Hel) :=
    integrable_count_iff.mpr (hasSum_fintype _).summable
  have hs : Integrable (fun ij : Hel × Hel => spinIntegrand A c (z, ij))
      ((Measure.count : Measure Hel).prod Measure.count) := by
    apply (integrable_prod_iff (Measurable.aestronglyMeasurable (measurable_of_countable _))).mpr
    refine ⟨ae_of_all _ hk, ?_⟩
    exact integrable_count_iff.mpr (hasSum_fintype _).summable
  change (∫ ij : Hel × Hel, spinIntegrand A c (z, ij) ∂Measure.count.prod Measure.count) = _
  rw [integral_prod _ hs]
  simp only [integral_count, spinIntegrand, ← Finset.mul_sum]
  by_cases h : A.bump (mixedRestRelativeCosine z) = 0
  · simp [h]
  · have hb := A.adjustment.2.1 (subset_tsupport A.bump h)
    rw [hspin z.1 z.2 (by unfold mixedRestRelativeCosine at hb; linarith [hb.1])
      (by unfold mixedRestRelativeCosine at hb; linarith [hb.2])]
    rfl

/-- Once the relative-cosine pushforward is identified, the measured
Cartesian Born pairing has the prescribed slope. -/
theorem mixedRestBorn_pairing_of_spin_sum_and_cosine (A : CollisionData) (c : Constants)
    (hspin : ∀ (v u : Angle), -1 < ⟪u.val, v.val⟫_ℝ → ⟪u.val, v.val⟫_ℝ < 1 →
      (∑ i, ∑ j, ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j‖ ^ 2) =
        128 * Real.pi ^ 2 * (1 + ⟪u.val, v.val⟫_ℝ) ^ 2)
    (hcos : Measure.map mixedRestRelativeCosine (phaseTwo.prod phaseTwo) =
      ENNReal.ofReal (1 / (128 * Real.pi ^ 2)) • volume.restrict (Ioo (-1 : ℝ) 1)) :
    2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re =
      physicalMixedAdjustmentSlope A := by
  rw [mixedRestBorn_pairing_of_spin_sum A c hspin, physicalMixedAdjustmentSlope]
  congr 1
  let f (b : ℝ) := A.bump b * (128 * Real.pi ^ 2 * (1 + b)^2)
  have hf : Measurable f :=
    (A.adjustment.1 0).1.continuous.measurable.mul (by fun_prop)
  have hβ : Measurable mixedRestRelativeCosine := by unfold mixedRestRelativeCosine; fun_prop
  change (∫ z : Angle × Angle, f (mixedRestRelativeCosine z) ∂(phaseTwo.prod phaseTwo)) = _
  rw [← integral_map hβ.aemeasurable hf.aestronglyMeasurable, hcos, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [smul_eq_mul, ← integral_const_mul]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
  apply integral_congr_ae
  refine ae_of_all _ fun b => ?_
  unfold f
  field_simp [Real.pi_ne_zero]

end QG.Scalar.Scattering
