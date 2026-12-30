import QG.Scalar.Measurements.Survey.Apparatus.NativeWriterWork

/-! Positivity and accrued norm variation of the physical writer drive. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness
open QG.Scalar.Laboratory.NativeWriterAdmission
open private drive_eq generator from QG.Scalar.Measurements.Survey.Apparatus.NativeWriterWork

set_option autoImplicit false

/-- Offsetting a self-adjoint contraction by the identity gives a positive operator. -/
theorem exchange_offset_nonnegative {K : Hilbert} (V : Op K) (hV : IsSelfAdjoint V)
    (hNorm : ‖V‖ ≤ 1) : 0 ≤ 1 + V := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
  have hSelf : IsSelfAdjoint (1 + V) := (show IsSelfAdjoint (1 : Op K) by simp).add hV
  intro v
  refine ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hSelf).coe_re_inner_apply_self v, ?_⟩
  rw [inner_re_symm (𝕜 := ℂ) ((1 + V) v) v]
  have hApp : ‖V v‖ ≤ ‖v‖ :=
    (V.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)).trans_eq (one_mul _))
  have hInner : |(⟪v, V v⟫_ℂ).re| ≤ ‖v‖ ^ 2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hApp (norm_nonneg v)).trans_eq (pow_two _).symm))
  change 0 ≤ (⟪v, (1 + V) v⟫_ℂ).re
  have hSelfRe : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rw [add_apply, one_apply_eq_self, inner_add_right, Complex.add_re, hSelfRe]
  linarith only [neg_le.mp ((neg_le_abs _).trans hInner)]

/-- The exact switch variation at a reached stop is the norm integral up to that stop. -/
theorem stationSwitchVariation_eq_integral {K : Hilbert} {V : ℝ → Op K} {a b t : ℝ}
    (trace : SwitchTrace V a b) (ht : t ∈ Icc a b) :
    switchVariation V a b t = ENNReal.ofReal (∫ s in a..t, ‖deriv V s‖) := by
  have hInt : IntegrableOn (deriv V) (Icc a t) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le trace.ordered).mp trace.finite).mono_set
      (Icc_subset_Icc_right ht.2)
  unfold switchVariation
  rw [min_eq_right ht.2, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  exact (ofReal_integral_eq_lintegral_ofReal hInt.norm
    (Eventually.of_forall fun _ => norm_nonneg _)).symm

/-- Every accrued variation is bounded by the integral on the entire switch. -/
theorem stationSwitchVariation_le_full {K : Hilbert} (V : ℝ → Op K) (a b t : ℝ) :
    switchVariation V a b t ≤
      ∫⁻ s in Icc a b, ENNReal.ofReal ‖deriv V s‖ :=
  lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _))

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- The writer's complete offset drive is positive at every time. -/
theorem writerDrive_nonnegative (W : Writer w S P A E β L C) (hL : 0 < L) (t : ℝ) :
    0 ≤ W.F t := by
  rw [drive_eq]
  have hPulse := W.length.2.2.1.2.2.2.2.1
  refine smul_nonneg (mul_nonneg (div_nonneg c.quantum.le hL.le) (hPulse _)) ?_
  exact Finset.sum_nonneg fun j _ => exchange_offset_nonnegative (W.V j) (W.cuts j).1 (W.cuts j).2.1

end QG.Scalar.Measurements.Stations
