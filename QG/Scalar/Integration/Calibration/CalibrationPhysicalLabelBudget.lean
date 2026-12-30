import QG.Scalar.Integration.Calibration.CutWeylDriftBudget
import QG.Scalar.Integration.Calibration.CalibrationLabelDilation
import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
import QG.Scalar.Geometry.Normalization.ContinuationScaleLabelWeights

/-! Weighted size of the two original calibration labels at a fixed date. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private calibrationReferenceLabel calibrationMoveLabel from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

private theorem weighted_amp_smul (w : Space3 → ℝ) (r : ℂ) (f : Amp) :
    weightAmp w (r • f) = r • weightAmp w f := by
  funext k
  exact smul_comm (w k : ℂ) r (f k)

private theorem normAmp_smul_eq {f : Amp} (hf : Amplitude f) (r : ℂ) :
    normAmp (r • f) = ‖r‖ * normAmp f := by
  rw [← ampLp_norm (amplitude_smul r hf), ampLp_smul r hf, norm_smul, ampLp_norm hf]

private theorem bare_norm_le_weighted {g : Amp} (hg : Amplitude g) (m : ℕ)
    (hw : Amplitude (weightAmp (labelWeight m) g)) :
    normAmp g ≤ normAmp (weightAmp (labelWeight m) g) := by
  apply normAmp_le_of_component_le hg hw
  intro k i
  change ‖g k i‖ ≤ ‖(labelWeight m k : ℂ) * g k i‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg m k)]
  exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one m k)

/-- Both original physical cut-Weyl labels have weighted norm at most a
fixed multiple of `R²` at a selected date. -/
theorem calibrationPhysicalLabel_rawBudget {c : Constants} {x : Realized c}
    {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {G : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation G J} {a : ℝ} {n : ℕ} (T : Control p w A a n)
    (hScale : scaleGen (toAmp units (A.y a)) T.velocity)
    (hSmooth : SmoothEnergy (toEnergy units T.velocity)) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      let f := calibrationReferenceLabel (c := c) R (A.y a)
      let b := calibrationMoveLabel T R
      ∀ g ∈ ({f, f + b} : Set Amp), Amplitude g ∧
        Amplitude (weightAmp (labelWeight m) g) ∧
        normAmp (weightAmp (labelWeight m) g) ≤ C * R ^ 2 := by
  let u := toAmp units (A.y a)
  let v := (multiplier T.diff T.mass : ℂ) • T.velocity
  have hu : Amplitude u := (A.lift a).2.2.1
  have hv : Amplitude v := amplitude_smul _ hScale.1
  have huW : Amplitude (weightAmp (labelWeight m) u) := continuation_macro_labelWeight A a m
  have hvW : Amplitude (weightAmp (labelWeight m) v) := by
    rw [weighted_amp_smul]
    exact amplitude_smul _ (continuation_scale_labelWeight A a hScale hSmooth m)
  let Nu := normAmp (weightAmp (labelWeight m) u)
  let Nv := normAmp (weightAmp (labelWeight m) v)
  let L := c.length * (Nu + Nv)
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hNu : 0 ≤ Nu := Real.sqrt_nonneg _
  have hNv : 0 ≤ Nv := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro R hR hScaleLength f b g hg
  let ℓ := length c R
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hScaleLength
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hℓbound : ℓ ^ (3 / 4 : ℝ) ≤ ℓ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hScaleLength (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have ef : f = (R : ℂ) • dilate ℓ u := rfl
  have eb : b = ((R⁻¹ : ℝ) : ℂ) • dilate ℓ v := by
    funext k i
    simp only [b, calibrationMoveLabel, v, ℓ, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hf : Amplitude f := ef ▸ amplitude_smul _ (dilate_valid hℓ hu)
  have hb : Amplitude b := eb ▸ amplitude_smul _ (dilate_valid hℓ hv)
  have hfW : Amplitude (weightAmp (labelWeight m) f) := by
    rw [ef, weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid m hℓ hu huW)
  have hbW : Amplitude (weightAmp (labelWeight m) b) := by
    rw [eb, weighted_amp_smul]
    exact amplitude_smul _ (labelWeight_dilate_valid m hℓ hv hvW)
  have hfNorm : normAmp (weightAmp (labelWeight m) f) ≤ c.length * Nu * R ^ 2 := by
    rw [ef, weighted_amp_smul, normAmp_smul_eq (labelWeight_dilate_valid m hℓ hu huW),
      Complex.norm_real, Real.norm_of_nonneg hR₀]
    calc
      _ ≤ R * (ℓ ^ (3 / 4 : ℝ) * Nu) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le m hScaleLength hu huW) hR₀
      _ ≤ R * (ℓ * Nu) := by gcongr
      _ = _ := by dsimp only [ℓ, length]; ring
  have hbNorm : normAmp (weightAmp (labelWeight m) b) ≤ c.length * Nv * R ^ 2 := by
    rw [eb, weighted_amp_smul, normAmp_smul_eq (labelWeight_dilate_valid m hℓ hv hvW),
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR₀)]
    calc
      _ ≤ R⁻¹ * (ℓ ^ (3 / 4 : ℝ) * Nv) :=
        mul_le_mul_of_nonneg_left (dilate_labelWeightedNorm_le m hScaleLength hv hvW) (inv_nonneg.mpr hR₀)
      _ ≤ R * (ℓ * Nv) := by
        have hInv := (inv_le_one_of_one_le₀ hR).trans hR
        gcongr
      _ = _ := by dsimp only [ℓ, length]; ring
  rcases Set.mem_insert_iff.mp hg with rfl | hMove
  · exact ⟨hf, hfW, hfNorm.trans (by dsimp only [L]; gcongr; exact le_add_of_nonneg_right hNv)⟩
  · rw [Set.mem_singleton_iff] at hMove
    rw [hMove, weighted_amp_add]
    refine ⟨amplitude_add hf hb, amplitude_add hfW hbW, (normAmp_add_bound hfW hbW).trans ?_⟩
    exact (add_le_add hfNorm hbNorm).trans_eq (by dsimp only [L]; ring)

/-- Both ordinary labels extracted from the actual before and moved cut Weyls
have weighted norm at most a fixed multiple of `R^4`. This includes the
coherent drift and uses the original native continuation and scale direction. -/
theorem calibrationPhysicalLabel_weightedBudget {c : Constants} {x : Realized c}
    {w : Field x} {J : ℝ} {p : Prior} {S : ScalarModel.BH.Shape} {δ : ℝ} {G : ScalarModel.BH.Geometry S δ}
    {A : Canonical.BH.Continuation G J} {a : ℝ} {n : ℕ} (T : Control p w A a n)
    (E : Shear c) (hScale : scaleGen (toAmp units (A.y a)) T.velocity)
    (hSmooth : SmoothEnergy (toEnergy units T.velocity)) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → 1 ≤ length c R →
      let f := calibrationReferenceLabel (c := c) R (A.y a)
      let b := calibrationMoveLabel T R
      ∀ g ∈ ({f, f + b} : Set Amp), Amplitude g ∧
        Amplitude (weightAmp (labelWeight m) (cutWeylOrdinaryLabel E g)) ∧
        normAmp (weightAmp (labelWeight m) (cutWeylOrdinaryLabel E g)) ≤ C * R ^ 4 := by
  obtain ⟨D, hD, hOrdinary⟩ := cutWeylOrdinaryLabel_weightedBudget E m
  obtain ⟨L, hL, hRaw⟩ := calibrationPhysicalLabel_rawBudget T hScale hSmooth m
  refine ⟨L + D * L ^ 2, by positivity, ?_⟩
  intro R hR hScaleLength f b g hg
  have hG := hRaw hR hScaleLength g hg
  obtain ⟨hFull, hFullNorm⟩ := hOrdinary hG.1 hG.2.1
  refine ⟨hG.1, hFull, hFullNorm.trans ?_⟩
  have hNonneg : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hWeighted := hG.2.2
  have hBare := (bare_norm_le_weighted hG.1 m hG.2.1).trans hG.2.2
  calc
    _ ≤ L * R ^ 2 + D * (L * R ^ 2) ^ 2 := by gcongr
    _ ≤ L * R ^ 4 + D * (L * R ^ 2) ^ 2 := by gcongr; norm_num
    _ = _ := by ring

end QG.Scalar.Integration
