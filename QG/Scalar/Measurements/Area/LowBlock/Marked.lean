import QG.Scalar.Measurements.Area.LowBlock.Mixed

/-! Square integrability of the two-slot mixed kernel for arbitrary
marked real white data. The dyadic single-leg majorant controls the
coefficient in a free momentum after the laboratory dilation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel Boson Boson.Removal Synthesis QG.Scalar.Binding.ReceiptWickExteriorSlice
open private mixedNormalization screenedRatio_smul from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickExteriorSlice
open private tensor_mem tensor from QG.Boson.PlaneSquare

set_option maxHeartbeats 900000

variable {L : ℝ}

/-- The actual laboratory weight in the free tensor/scalar chart. -/
theorem labWeight_eq (cut : ShearCut) (L : ℝ) (p : MomentumPair) :
    labWeight cut L p =
      cut.weight ![L⁻¹ • p.1, L⁻¹ • (-p.1-p.2), L⁻¹ • p.2] := by
  unfold labWeight
  congr 1
  funext j
  fin_cases j
  · rfl
  · rfl
  · change L⁻¹ • (-p.1 - (-p.1-p.2)) = L⁻¹ • p.2
    rw [sub_sub_cancel]

theorem labWeight_measurable (cut : ShearCut) (L : ℝ) : Measurable (labWeight cut L) := by
  simp_rw [funext (labWeight_eq cut L)]
  refine (measurable_weight cut).comp (measurable_pi_iff.mpr fun j => ?_)
  fin_cases j <;> dsimp <;> fun_prop

private theorem ratio_majorant {C : ℝ} (hC : ∀ (cut : ShearCut) (k : Shell 3) (i : Fin 3),
    cut.weight k * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖) ≤ C * shellMajorant cut.first (k i))
    (cut : ShearCut) (k l : Space3) (i j : Axis) :
    |cut.weight ![-k-l,k,l] * screenedRatio k l i j| ≤
      C * shellMajorant cut.first (-k-l) := by
  let a := ‖k‖ + ‖l‖ + ‖-k-l‖
  let w := cut.weight ![-k-l,k,l]
  have hw : 0 ≤ w := (weight_bounds cut _).1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hk : ‖k‖ ≤ a := by dsimp [a]; linarith [norm_nonneg l, norm_nonneg (-k-l)]
  have num : |k i * k j| ≤ a^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul ((PiLp.norm_apply_le k i).trans hk) ((PiLp.norm_apply_le k j).trans hk)
      (abs_nonneg _) ha
  have hratio : |screenedRatio k l i j| ≤ a / Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) := by
    rw [screenedRatio,abs_div,abs_neg,abs_of_nonneg
      (show 0 ≤ Real.sqrt (‖k‖ * ‖l‖ * ‖-k-l‖) * a by positivity)]
    rcases ha.eq_or_lt with h | h
    · change _ / (_ * a) ≤ a / _
      rw [← h,mul_zero,div_zero,zero_div]
    exact (div_le_div_of_nonneg_right num (by positivity)).trans_eq (by
      change a^2 / (_ * a) = _
      rw [pow_two, mul_div_mul_right _ _ h.ne'])
  rw [abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left hratio hw).trans ?_
  have ht := hC cut ![-k-l,k,l] 0
  rw [Fin.sum_univ_three,Fin.prod_univ_three] at ht
  change w * (‖-k-l‖ + ‖k‖ + ‖l‖) / Real.sqrt (‖-k-l‖ * ‖k‖ * ‖l‖) ≤ _ at ht
  rwa [show a = ‖-k-l‖ + ‖k‖ + ‖l‖ by unfold a; ring,
    show ‖k‖ * ‖l‖ * ‖-k-l‖ = ‖-k-l‖ * ‖k‖ * ‖l‖ by ring, ← mul_div_assoc]

theorem markedEntry_mem (c : Constants) (cut : ShearCut) (hL : 0 < L)
    {d : Amp} (hd : Amplitude d) (i j : Axis) :
    MemLp (markedEntry c cut L d i j) 2 volume := by
  obtain ⟨C,hC,hm⟩ := dyadic_bound
  let u (k : Space3) := shellMajorant cut.first (L⁻¹ • k)
  let b := |2 * mixedNormalization c| * Real.sqrt L⁻¹ * C
  have hu : MemLp u 2 volume := by
    change MemLp (shellMajorant cut.first ∘ fun k : Space3 => L⁻¹ • k) 2 volume
    apply MemLp.comp_of_map _ (measurable_const_smul L⁻¹).aemeasurable
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne')]
    exact (shellMajorant_mem cut.first).smul_measure ENNReal.ofReal_ne_top
  have hp := (tensor_mem (hu.const_mul b) (hd.1 sc).norm).comp_measurePreserving
    (plane_pair 0 2 (by decide))
  have hB : AEStronglyMeasurable (markedEntry c cut L d i j) volume := by
    have hx : Measurable (fun p : MomentumPair => screenedRatio (-p.1-p.2) p.2 i j) := by
      unfold screenedRatio
      fun_prop
    exact ((measurable_const.mul (labWeight_measurable cut L)).mul hx).complex_ofReal.aestronglyMeasurable.mul
      ((hd.1 sc).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2))
  refine hp.mono' hB (ae_of_all _ fun p => ?_)
  change ‖markedEntry c cut L d i j p‖ ≤ b * u p.1 * ‖d (-p.1-p.2) sc‖
  rw [markedEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have eq : -(L⁻¹ • (-p.1-p.2)) - L⁻¹ • p.2 = L⁻¹ • p.1 := by
    rw [← smul_neg, ← smul_sub]
    congr 1
    abel
  have hr := ratio_majorant hm cut (L⁻¹ • (-p.1-p.2)) (L⁻¹ • p.2) i j
  rw [eq, ← labWeight_eq, screenedRatio_smul (inv_pos.mpr hL)] at hr
  rw [mul_assoc,abs_mul]
  have hq : |labWeight cut L p * screenedRatio (-p.1-p.2) p.2 i j| ≤
      Real.sqrt L⁻¹ * (C * u p.1) := by
    have hh : 0 < Real.sqrt L⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hL)
    rw [mul_left_comm,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_le_iff₀ hh] at hr
    exact hr
  exact (mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans_eq (by unfold b; ring)

theorem scaledShear_scalar {c : Constants} (a : Shear c) (hL : 0 < L)
    {d : realFrameSpace} (hd : ScalarOnly (frameRep d)) (u v : realFrameSpace) :
    scaledShear a hL d u v =
      (∫ p, placement c a.cut L (frameRep d) (frameRep u) (frameRep v) p).re +
      (∫ p, placement c a.cut L (frameRep d) (frameRep v) (frameRep u) p).re :=
  scaledShear_mixed a hL hd (markedEntry_mem c a.cut hL (frameRep_real d).1) u v

end QG.Scalar.Measurements.Area.LowBlock
