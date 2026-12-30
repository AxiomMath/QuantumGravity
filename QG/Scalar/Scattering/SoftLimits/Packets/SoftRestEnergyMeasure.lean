import QG.Scalar.Scattering.SoftLimits.Packets.SoftHilbertSchmidt

/-! Lorentz transport of the separately measured soft leg. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The soft rest energy of a boosted null momentum is its original energy. -/
theorem restSoftEnergy_boostMomentum (P : Four) (hP : ‖P.2‖ < P.1) (k : Space3) :
    restSoftEnergy P (boostMomentum P k) = ‖k‖ := by
  let m := invariantMass P
  let r := ‖k‖
  let b := ⟪P.2,k⟫_ℝ
  let a := (r + b / (P.1 + m)) / m
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hE : 0 < P.1 := (norm_nonneg _).trans_lt hP
  have hm₂ : ‖P.2‖^2 = P.1^2 - m^2 := by linarith [invariantMass_sq_of_future P hP]
  have hn : ‖boostMomentum P k‖ = (P.1 * r + b) / m :=
    (boostTo_null_energy P hP k).symm
  change -(-P.1 * ‖boostMomentum P k‖ + ⟪P.2, k + a • P.2⟫_ℝ) / m = r
  rw [hn, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hm₂]
  change -(-P.1 * ((P.1 * r + b) / m) + (b + a * (P.1^2 - m^2))) / m = r
  unfold a
  field_simp [hm.ne', (add_pos hE hm).ne']
  ring

/-- Transport the physical one-leg density, including its Fourier normalization. -/
theorem lintegral_legMeasure_boostMomentum (P : Four) (hP : ‖P.2‖ < P.1)
    (f : Space3 → ℝ≥0∞) :
    (∫⁻ k, ENNReal.ofReal (legMeasure k) * f (boostMomentum P k)) =
      ∫⁻ k, ENNReal.ofReal (legMeasure k) * f k := by
  let C := ((2 * Real.pi)^3)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have hleg (k : Space3) : ENNReal.ofReal (legMeasure k) =
      ENNReal.ofReal C * ENNReal.ofReal ((2 * ‖k‖)⁻¹) := by
    rw [← ENNReal.ofReal_mul hC]
    unfold legMeasure C
    rw [← mul_inv, ← mul_assoc]
  simp_rw [hleg, mul_assoc, lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  rw [lintegral_boostMomentum P hP f]

/-- The invariant inverse-soft-energy-square integral agrees exactly with the
rest-frame logarithm, for unrestricted timelike boosts. -/
theorem lintegral_restSoftEnergy_inv_sq (P : Four) (hP : ‖P.2‖ < P.1)
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) :
    (∫⁻ k in (restSoftEnergy P) ⁻¹' Icc lo hi,
      ENNReal.ofReal (legMeasure k / (restSoftEnergy P k)^2)) =
      solid univ * ENNReal.ofReal (Real.log (hi / lo) / ((2 * Real.pi)^3 * 2)) := by
  let U := restSoftEnergy P ⁻¹' Icc lo hi
  let f := U.indicator (fun k => ENNReal.ofReal ((restSoftEnergy P k)^2)⁻¹)
  have hU : MeasurableSet U := by
    have h : Measurable (restSoftEnergy P) := by unfold restSoftEnergy minkowski nullVec; fun_prop
    exact h measurableSet_Icc
  have hsplit (k : Space3) (x : ℝ) : ENNReal.ofReal (legMeasure k / x^2) =
      ENNReal.ofReal (legMeasure k) * ENNReal.ofReal ((x^2)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by unfold legMeasure; positivity), div_eq_mul_inv]
  calc
    _ = ∫⁻ k, ENNReal.ofReal (legMeasure k) * f k := by
      rw [← lintegral_indicator hU]
      refine lintegral_congr fun k => ?_
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk, show f k = ENNReal.ofReal ((restSoftEnergy P k)^2)⁻¹
          from indicator_of_mem hk _, hsplit]
      · rw [indicator_of_notMem hk, show f k = 0 from indicator_of_notMem hk _, mul_zero]
    _ = ∫⁻ k, ENNReal.ofReal (legMeasure k) * f (boostMomentum P k) :=
      (lintegral_legMeasure_boostMomentum P hP f).symm
    _ = ∫⁻ k in softEnergyBand lo hi, ENNReal.ofReal (legMeasure k / ‖k‖^2) := by
      rw [← lintegral_indicator (measurableSet_softEnergyBand lo hi)]
      refine lintegral_congr fun k => ?_
      have hk : boostMomentum P k ∈ U ↔ k ∈ softEnergyBand lo hi := by
        change restSoftEnergy P (boostMomentum P k) ∈ Icc lo hi ↔ _
        rw [restSoftEnergy_boostMomentum P hP k]
        rfl
      by_cases h : k ∈ softEnergyBand lo hi
      · rw [indicator_of_mem h, hsplit, show f (boostMomentum P k) =
          ENNReal.ofReal ((restSoftEnergy P (boostMomentum P k))^2)⁻¹
          from indicator_of_mem (hk.mpr h) _, restSoftEnergy_boostMomentum P hP k]
      · rw [indicator_of_notMem h, show f (boostMomentum P k) = 0
          from indicator_of_notMem (fun hh => h (hk.mp hh)) _, mul_zero]
    _ = _ := lintegral_softInverseSquare hlo hhi

end QG.Scalar.Scattering
