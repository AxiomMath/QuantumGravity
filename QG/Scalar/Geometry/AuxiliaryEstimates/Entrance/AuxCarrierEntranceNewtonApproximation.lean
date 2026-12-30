import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalNormalization

/-! The normalized smooth Newton source converges to point evaluation
under convolution against a bounded continuous function. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private radiusSq radiusPower radiusPower_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalNormalization

private theorem regularizedNewtonMass_scale {ε : ℝ} (hε : 0 < ε) (y : Space3) :
    regularizedNewtonMass ε (ε • y) = (ε ^ 3)⁻¹ * regularizedNewtonMass 1 y := by
  have hSq : radiusSq ε (ε • y) = ε ^ 2 * radiusSq 1 y := by
    simp only [radiusSq, norm_smul, Real.norm_of_nonneg hε.le, mul_pow, one_pow]
    ring
  have hPow : (ε ^ 2) ^ (-7 / 2 : ℝ) = (ε ^ 7)⁻¹ := by
    rw [← Real.rpow_two ε, ← Real.rpow_mul hε.le, show (2 : ℝ) * (-7 / 2) = -7 by norm_num,
      Real.rpow_neg hε.le, Real.rpow_ofNat]
  simp only [regularizedNewtonMass, radiusPower, hSq,
    Real.mul_rpow (sq_nonneg ε) (by unfold radiusSq; positivity : 0 ≤ radiusSq 1 y), hPow, one_pow]
  field_simp [hε.ne']

private theorem regularizedNewtonMass_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (regularizedNewtonMass ε) :=
  continuous_const.mul (radiusPower_smooth hε _ (n := 0)).continuous

theorem integrable_regularizedNewtonMass_mul {ε B : ℝ} (hε : 0 < ε)
    {u : Function3} (hu : Continuous u) (hB : ∀ y, ‖u y‖ ≤ B) (x : Space3) :
    Integrable (fun y => regularizedNewtonMass ε (x-y) * u y) := by
  have hMass := ((volume : Measure Space3).measurePreserving_sub_left x).integrable_comp_of_integrable
    (regularizedNewtonMass_integrable hε)
  apply (hMass.mul_const B).mono' (((regularizedNewtonMass_continuous hε).comp
    (continuous_const.sub continuous_id)).mul hu).aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    change ‖regularizedNewtonMass ε (x-y) * u y‖ ≤ regularizedNewtonMass ε (x-y) * B
    rw [norm_mul, Real.norm_of_nonneg (regularizedNewtonMass_nonneg ε (x-y))]
    exact mul_le_mul_of_nonneg_left (hB y) (regularizedNewtonMass_nonneg ε (x-y))

private theorem integral_regularizedNewtonMass_scale {ε : ℝ} (hε : 0 < ε)
    (u : Function3) (x : Space3) :
    (∫ y, regularizedNewtonMass ε (x-y) * u y) =
      ∫ y, regularizedNewtonMass 1 y * u (x - ε • y) := by
  let v : Function3 := fun y => regularizedNewtonMass ε y * u (x-y)
  have hReflect : (∫ y, regularizedNewtonMass ε (x-y) * u y) = ∫ y, v y := by
    have h := ((volume : Measure Space3).measurePreserving_sub_left x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding v
    have hSub (y : Space3) : x - (x - y) = y := by abel
    change (∫ y, regularizedNewtonMass ε (x-y) * u (x - (x-y))) = ∫ y, v y at h
    simpa only [hSub] using h
  have hScale (y : Space3) : v (ε • y) = (ε ^ 3)⁻¹ * (regularizedNewtonMass 1 y * u (x - ε • y)) := by
    simp only [v, regularizedNewtonMass_scale hε, mul_assoc]
  have h := (volume : Measure Space3).integral_comp_smul_of_nonneg v ε (hR := hε.le)
  simp only [hScale, integral_const_mul, finrank_euclideanSpace_fin, smul_eq_mul] at h
  exact hReflect.trans ((mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ hε.ne')) h).symm)

theorem tendsto_integral_regularizedNewtonMass_mul {u : Function3} (hu : Continuous u)
    {B : ℝ} (hB : ∀ y, ‖u y‖ ≤ B) (x : Space3) :
    Tendsto (fun ε : ℝ => ∫ y, regularizedNewtonMass ε (x-y) * u y)
      (𝓝[>] 0) (𝓝 (u x)) := by
  have hMeas (ε : ℝ) : AEStronglyMeasurable
      (fun y => regularizedNewtonMass 1 y * u (x - ε • y)) (volume : Measure Space3) := by
    have hArg : Continuous (fun y : Space3 => x - ε • y) := by fun_prop
    exact ((regularizedNewtonMass_continuous zero_lt_one).mul (hu.comp hArg)).aestronglyMeasurable
  have hlim : Tendsto (fun ε : ℝ => ∫ y, regularizedNewtonMass 1 y * u (x - ε • y))
      (𝓝 0) (𝓝 (∫ y, regularizedNewtonMass 1 y * u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => regularizedNewtonMass 1 y * B)
      (.of_forall hMeas)
      (.of_forall fun ε => .of_forall fun y => ?_)
      ((regularizedNewtonMass_integrable zero_lt_one).mul_const B) (.of_forall fun y => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (regularizedNewtonMass_nonneg 1 y)]
      exact mul_le_mul_of_nonneg_left (hB _) (regularizedNewtonMass_nonneg 1 y)
    · have hc : Continuous (fun ε : ℝ => regularizedNewtonMass 1 y * u (x - ε • y)) :=
        continuous_const.mul (hu.comp (continuous_const.sub (continuous_id.smul continuous_const)))
      simpa only [zero_smul, sub_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hInt : (∫ y, regularizedNewtonMass 1 y * u x) = u x := by
    rw [integral_mul_const, integral_regularizedNewtonMass zero_lt_one, one_mul]
  rw [hInt] at hlim
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_regularizedNewtonMass_scale hε u x).symm

end QG.Scalar.Geometry.AuxiliaryPrice
