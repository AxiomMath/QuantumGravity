import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

/-! Fixed-scale continuity of the Newton charge coefficients along an L²-continuous path. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private newtonChargeWeight_abs_le_cap from QG.Scalar.Fields.Newton.Profiles.NewtonChargeScaling
open private broad_linear_weight_smul from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

set_option autoImplicit false

private theorem broad_charge_label_bound (c : Constants) (L B t : ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k, |labelWeight m k * newtonChargeWeight c L B t k| ≤ C := by
  let R := max 1 ((L * (Real.sqrt B)⁻¹) / c.length)
  have hR : 1 ≤ R := le_max_left _ _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let C := (1 + R)^m * (c.length^2 * (2 * R^2 + R))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun k => ?_⟩
  by_cases hSupport : frequency c k ≤ L * (Real.sqrt B)⁻¹
  · by_cases hz : k = 0
    · have hZero : newtonChargeWeight c L B t k = 0 := by
        rw [newtonChargeWeight, ite_eq_left hSupport, hz]
        simp [frequency, min_eq_left (sq_nonneg (L*t))]
      simpa [hZero] using hC
    have hk : 0 < ‖k‖ := norm_pos_iff.mpr hz
    have hkR : ‖k‖ ≤ R :=
      (le_div_iff₀ hLength).2 (by simpa only [frequency, mul_comm] using hSupport)
        |>.trans (le_max_right _ _)
    have hSingular : ‖k‖ ^ (-3/4 : ℝ) ≤ 1 + ‖k‖⁻¹ := by
      by_cases hOne : ‖k‖ ≤ 1
      · have h := Real.rpow_le_rpow_of_exponent_ge hk hOne (by norm_num : (-1 : ℝ) ≤ -3/4)
        rw [Real.rpow_neg_one] at h
        linarith
      · have h := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (lt_of_not_ge hOne))
          (by norm_num : (-3/4 : ℝ) ≤ 0)
        linarith only [h, inv_nonneg.mpr hk.le]
    have hCharge : 0 ≤ newtonChargeWeight c L B t k := by
      rw [newtonChargeWeight, ite_eq_left hSupport]
      exact le_min (sq_nonneg _) (sq_nonneg _)
    have hPower : (1 + ‖k‖)^m ≤ (1 + R)^m :=
      pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hkR) _
    have hSquare : ‖k‖^2 ≤ R^2 := pow_le_pow_left₀ hk.le hkR _
    have hCancel : (2 + ‖k‖⁻¹) * ‖k‖^2 = 2 * ‖k‖^2 + ‖k‖ := by
      field_simp [hk.ne']
    rw [abs_of_nonneg (mul_nonneg (labelWeight_nonneg m k) hCharge)]
    calc
      labelWeight m k * newtonChargeWeight c L B t k
          ≤ labelWeight m k * frequency c k ^ 2 :=
        mul_le_mul_of_nonneg_left (newtonChargeWeight_le_square c L B t k)
          (labelWeight_nonneg m k)
      _ = (1 + ‖k‖)^m * (c.length^2 * ((1 + ‖k‖ ^ (-3/4 : ℝ)) * ‖k‖^2)) := by
        rw [labelWeight, frequency, mul_pow]
        ring
      _ ≤ (1 + ‖k‖)^m * (c.length^2 * ((2 + ‖k‖⁻¹) * ‖k‖^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        linarith only [hSingular]
      _ ≤ C := by
        rw [hCancel]
        dsimp only [C]
        gcongr
  · simpa [newtonChargeWeight, hSupport] using hC

private theorem broad_charge_weight_continuous {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s)) (hc : ContinuousOn (fun s => ampLp (f s)) I)
    {w : Space3 → ℝ} (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C) (hDom : ∀ k, |w k| ≤ C) :
    (∀ s, Amplitude (weightAmp w (f s))) ∧ ContinuousOn (fun s => ampLp (weightAmp w (f s))) I := by
  have hBudget {g : Amp} (hg : Amplitude g) :
      Amplitude (weightAmp w g) ∧ normAmp (weightAmp w g) ≤ C * normAmp g := by
    have hOne : weightAmp (fun _ => 1) g = g := by
      funext k i
      simp [weightAmp]
    simpa only [hOne] using weightAmp_budget hg hw (hOne.symm ▸ hg) hC
      (W := fun _ => 1) (fun k => by simpa only [abs_one, mul_one] using hDom k)
  have hAmplitude (s : ℝ) := (hBudget (hf s)).1
  refine ⟨hAmplitude, fun t ht => ?_⟩
  change Tendsto (fun s => ampLp (weightAmp w (f s))) (𝓝[I] t) (𝓝 (ampLp (weightAmp w (f t))))
  apply (ampLp_tendsto hAmplitude (hAmplitude t)).2
  have hInput := (ampLp_tendsto hf (hf t)).1 (hc t ht)
  have hLimit : Tendsto (fun s => C * normAmp (f s - f t)) (𝓝[I] t) (𝓝 0) := by
    simpa only [mul_zero] using hInput.const_mul C
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => ?_) hLimit
  rw [← weightAmp_sub]
  exact (hBudget (amplitude_sub (hf s) (hf t))).2

/-- Both coefficients of the fixed-scale Newton charge vary continuously in the amplitude norm. -/
theorem broad_charge_continuous (c : Constants) (L B t : ℝ) {I : Set ℝ} {f : ℝ → Amp}
    (hf : ∀ s, Amplitude (f s)) (hc : ContinuousOn (fun s => ampLp (f s)) I) :
    ContinuousOn (fun s => newtonProfileCentre c L B t (f s)) I ∧
      ∀ m, ContinuousOn (fun s => ampLp (weightAmp (labelWeight m)
        (Complex.I • weightAmp (newtonChargeWeight c L B t) (f s)))) I := by
  let w := newtonChargeWeight c L B t
  have hw : Measurable w := newtonChargeWeight_measurable c L B t
  obtain ⟨hAmplitude, hContinuous⟩ := broad_charge_weight_continuous hf hc hw
    (sq_nonneg (L*t)) (newtonChargeWeight_abs_le_cap c L B t)
  constructor
  · have hInner : ContinuousOn (fun s => (⟪ampLp (f s), ampLp (weightAmp w (f s))⟫_ℂ).re) I :=
      Complex.continuous_re.comp_continuousOn (hc.inner hContinuous)
    refine hInner.congr fun s _ => ?_
    exact (congrArg Complex.re (ampLp_inner (hf s) (hAmplitude s))).symm
  · intro m
    obtain ⟨C, hC, hDom⟩ := broad_charge_label_bound c L B t m
    obtain ⟨hWeighted, hCont⟩ := broad_charge_weight_continuous hf hc
      ((LabelBounds.measurable_labelWeight m).mul hw) hC hDom
    refine (hCont.const_smul Complex.I).congr fun s _ => ?_
    rw [broad_linear_weight_smul]
    exact ampLp_smul Complex.I (hWeighted s)

end QG.Scalar.Dynamics.Radiation
