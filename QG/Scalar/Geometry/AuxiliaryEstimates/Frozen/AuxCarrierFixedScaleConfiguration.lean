import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenReachedEnergy

/-! The fixed-scale continuation uses the exact configuration rate,
which is already a component of the symmetrized energy. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderCutRescaledWeight rescaledCutWeight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget

/-- On the literal projected evolution, the high configuration
increment is bounded by the unsigned integral of the high rate
energy on either side of the entrance. -/
theorem carrierReachedConfigurationHigh_le_integral_energy
    {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    (s m n : ℕ) (ε Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    {r : ℝ} (hr : 0 < r) (u : ℝ → CylinderReducedState)
    (hFlow : ∀ t ∈ Ioo (-r) r,
      HasDerivAt u (cylinderCompressedField P M s n Q a (u t)) t)
    (hInitial : ∀ j, u 0 (.inl j) = 0)
    (B : ℝ → Index → Index → CylinderL1)
    (hB : ∀ t ∈ Ioo (-r) r, (∑ b, ∑ k, ‖B t b k‖) ≤ 1/2) :
    let E t := Real.sqrt (carrierSymmetricEnergySq ε m n (B t) (fun k => u t (.inr k)))
    ContinuousOn E (Ioo (-r) r) →
    ∀ t ∈ Ioo (-r) r,
      carrierReachedConfigurationHigh ε m n (u t) ≤ 2 * ∫ x in Ι 0 t, E x := by
  intro E hE t ht
  have hZero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hSub : uIcc 0 t ⊆ Ioo (-r) r := ordConnected_Ioo.uIcc_subset hZero ht
  let W := (cylinderCutRescaledWeight ε m n).restrictScalars ℝ
  have hBound (x : ℝ) (hx : x ∈ Ioo (-r) r) (j : ReducedComponent) :
      ‖W (u x (.inr (0,j)))‖ ≤ 2 * E x := by
    apply ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
    rw [ofReal_norm]
    change ‖cylinderCutRescaledWeight ε m n (u x (.inr (0,j)))‖ₑ ≤ _
    rw [enorm_cylinderCutRescaledWeight]
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (enorm_carrierSymmetricEnergySq_controls_rate ε m n (B x) (fun k => u x (.inr k)) (hB x hx) (0,j))
    filter_upwards [cylinderCut_ae n (u x (.inr (0,j)))] with p hp
    by_cases hp' : p ∈ cylinderCutSet n
    · simp only [rescaledCutWeight, cylinderRescaledMode, indicator_of_mem hp', hp]
    · simp only [rescaledCutWeight, cylinderRescaledMode, indicator_of_notMem hp', hp,
        zero_mul, mul_zero]
  refine (pi_norm_le_iff_of_nonneg ?_).mpr ?_
  · exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_uIoc fun _ _ => Real.sqrt_nonneg _)
  intro j
  let f (x : ℝ) := W (u x (.inr (0,j)))
  have hf : ContinuousOn f (Ioo (-r) r) := W.continuous.comp_continuousOn
    (fun x hx => ((hasDerivAt_pi.mp (hFlow x hx)) (.inr (0,j))).continuousAt.continuousWithinAt)
  have hd (x : ℝ) (hx : x ∈ uIcc 0 t) :
      HasDerivAt (fun y => W (u y (.inl j))) (f x) x :=
    W.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_pi.mp (hFlow x (hSub hx))) (.inl j))
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hf.mono hSub).intervalIntegrable
  rw [hInitial j, map_zero, sub_zero] at hInt
  change ‖W (u t (.inl j))‖ ≤ _
  rw [← hInt, ← integral_const_mul]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_on
      ((hf.norm.mono hSub).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
      (((continuousOn_const.mul hE).mono hSub).integrableOn_compact isCompact_uIcc |>.mono_set uIoc_subset_uIcc)
      measurableSet_uIoc fun x hx => hBound x (hSub (uIoc_subset_uIcc hx)) j)

end QG.Scalar.Geometry.AuxiliaryPrice
