import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! Quantitative propagation of supplied label norms with the actual physical dilation. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private weighted_amp_smul normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-- At a common label order, the actual two cut-Weyl labels cost at most
a fixed multiple of the two undilated budgets times the squared radius. -/
theorem calibrationPhysicalLabels_of_weightedRays {c : Constants} {x : Realized c}
    {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {G : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation G J} {a : ℝ} {n : ℕ} (T : Control p w A a n) (m : ℕ)
    {U V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (huW : Amplitude (weightAmp (labelWeight m) (toAmp units (A.y a))))
    (huN : normAmp (weightAmp (labelWeight m) (toAmp units (A.y a))) ≤ U)
    (hv : Amplitude T.velocity)
    (hvW : Amplitude (weightAmp (labelWeight m) T.velocity))
    (hvN : normAmp (weightAmp (labelWeight m) T.velocity) ≤ V)
    (hMultiplier : |multiplier T.diff T.mass| ≤ W)
    {R : ℝ} (hR : 1 ≤ R) (hLength : 1 ≤ length c R) :
    let f := calibrationReferenceLabel (c := c) R (A.y a)
    let b := calibrationMoveLabel T R
    ∀ g ∈ ({f, f + b} : Set Amp), Amplitude g ∧
      Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤ (c.length * (U + W * V)) * R ^ 2 := by
  intro f b g hg
  let u := toAmp units (A.y a)
  let v := (multiplier T.diff T.mass : ℂ) • T.velocity
  let ℓ := length c R
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hLength
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hu : Amplitude u := (A.lift a).2.2.1
  have hv' : Amplitude v := amplitude_smul _ hv
  have hvW' : Amplitude (weightAmp (labelWeight m) v) := by
    change Amplitude (weightAmp (labelWeight m) ((multiplier T.diff T.mass : ℂ) • T.velocity))
    rw [weighted_amp_smul]
    exact amplitude_smul _ hvW
  have hvN' : normAmp (weightAmp (labelWeight m) v) ≤ W * V := by
    change normAmp (weightAmp (labelWeight m) ((multiplier T.diff T.mass : ℂ) • T.velocity)) ≤ _
    rw [weighted_amp_smul, normAmp_smul_eq hvW, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hMultiplier hvN (Real.sqrt_nonneg _) hW
  have hℓbound : ℓ ^ (3 / 4 : ℝ) ≤ ℓ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hLength (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have ef : f = (R : ℂ) • dilate ℓ u := rfl
  have eb : b = ((R⁻¹ : ℝ) : ℂ) • dilate ℓ v := by
    funext k i
    simp only [b, calibrationMoveLabel, v, ℓ, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hf : Amplitude f := ef ▸ amplitude_smul _ (dilate_valid hℓ hu)
  have hb : Amplitude b := eb ▸ amplitude_smul _ (dilate_valid hℓ hv')
  have hfW : Amplitude (weightAmp (labelWeight m) f) := by
    rw [ef, weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid m hℓ hu huW)
  have hbW : Amplitude (weightAmp (labelWeight m) b) := by
    rw [eb, weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid m hℓ hv' hvW')
  have hfN : normAmp (weightAmp (labelWeight m) f) ≤ c.length * U * R ^ 2 := by
    rw [ef, weighted_amp_smul, normAmp_smul_eq (labelWeight_dilate_valid m hℓ hu huW),
      Complex.norm_real, Real.norm_of_nonneg hR₀]
    calc
      _ ≤ R * (ℓ ^ (3 / 4 : ℝ) * normAmp (weightAmp (labelWeight m) u)) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le m hLength hu huW) hR₀
      _ ≤ R * (ℓ * U) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hℓbound huN (Real.sqrt_nonneg _) hℓ.le) hR₀
      _ = _ := by dsimp only [ℓ, length]; ring
  have hbN : normAmp (weightAmp (labelWeight m) b) ≤ c.length * (W * V) * R ^ 2 := by
    rw [eb, weighted_amp_smul, normAmp_smul_eq (labelWeight_dilate_valid m hℓ hv' hvW'),
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR₀)]
    calc
      _ ≤ R⁻¹ * (ℓ ^ (3 / 4 : ℝ) * normAmp (weightAmp (labelWeight m) v)) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le m hLength hv' hvW') (inv_nonneg.mpr hR₀)
      _ ≤ R * (ℓ * (W * V)) := by
        have hInv := (inv_le_one_of_one_le₀ hR).trans hR
        exact mul_le_mul hInv (mul_le_mul hℓbound hvN' (Real.sqrt_nonneg _) hℓ.le)
          (mul_nonneg (Real.rpow_nonneg hℓ.le _) (Real.sqrt_nonneg _)) hR₀
      _ = _ := by dsimp only [ℓ, length]; ring
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact ⟨hf, hfW, hfN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hW hV))
        (Real.sqrt_nonneg _)) (sq_nonneg R))⟩
  · rw [Set.mem_singleton_iff] at hg
    rw [hg, weighted_amp_add]
    refine ⟨amplitude_add hf hb, amplitude_add hfW hbW, (normAmp_add_bound hfW hbW).trans ?_⟩
    exact (add_le_add hfN hbN).trans_eq (by ring)

end QG.Scalar.Integration
