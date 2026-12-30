import QG.Scalar.Fields.Reconstruction.ProbeRemovalLinear
import QG.Scalar.Fields.Operators.Frequency

/-! Physical and dimensionless forms of the natural probe weight. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

variable {c : Constants}

private theorem probeRemovalWeight_nonneg (m : ℕ) (k : Space3) :
    0 ≤ probeRemovalWeight m k :=
  mul_nonneg (by positivity) (removalWeight_nonneg k)

private theorem measurable_probeRemovalWeight (m : ℕ) :
    Measurable (probeRemovalWeight m) :=
  ((measurable_const.add measurable_norm).pow_const m).mul measurable_removalWeight

/-- A canonical probe has the exact one-leg removal weight at each
polynomial order. The comparison is uniform over the label. -/
theorem probeRemoval_of_probe (m : ℕ) {f : Amp} (hf : Probe c f) :
    Amplitude (weightAmp (probeRemovalWeight m) f) := by
  let h := c.hbar
  let A := max (1 : ℝ) h⁻¹
  let B := max (1 : ℝ) (Real.sqrt h)
  have hh : 0 < h := c.quantum
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hDom (k : Space3) : probeRemovalWeight m k ≤
      (A^m*B) * ((1 + h*‖k‖)^m * (1+(Real.sqrt (h*‖k‖))⁻¹)) := by
    have ha (u : ℝ) (hu : 0 ≤ u) : 1+u ≤ A*(1+h*u) := by
      have h₁ : 1 ≤ A := le_max_left _ _
      have h₂ : 1 ≤ A*h :=
        (inv_mul_cancel₀ hh.ne').ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
      rw [mul_add, mul_one, ← mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right h₂ hu, h₁]
    have hb (u : ℝ) (hu : 0 ≤ u) : 1+u^(-1/2 : ℝ) ≤
        B*(1+(Real.sqrt (h*u))⁻¹) := by
      have h₁ : 1 ≤ B := le_max_left _ _
      have hroot : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
      have h₂ : 1 ≤ B*(Real.sqrt h)⁻¹ :=
        (mul_inv_cancel₀ hroot.ne').ge.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hroot.le))
      rw [Real.sqrt_mul hh.le, mul_inv, mul_add, mul_one, ← mul_assoc]
      rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hu]
      simp only [Real.sqrt_eq_rpow] at h₂ ⊢
      exact add_le_add h₁ (le_mul_of_one_le_left
        (inv_nonneg.mpr (Real.rpow_nonneg hu (1/2))) h₂)
    unfold probeRemovalWeight removalWeight
    calc
      _ ≤ (A*(1+h*‖k‖))^m * (B*(1+(Real.sqrt (h*‖k‖))⁻¹)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (ha _ (norm_nonneg _)) m)
          (hb _ (norm_nonneg _)) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hMajor := amplitude_smul ((A^m*B : ℝ) : ℂ) (hf.2 m)
  refine ⟨fun i => (hMajor.1 i).mono ?_ (ae_of_all _ fun k => ?_), ?_⟩
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_probeRemovalWeight m)).aestronglyMeasurable.mul (hf.1.1 i).aestronglyMeasurable
  · let W := (1+h*‖k‖)^m*(1+(Real.sqrt (h*‖k‖))⁻¹)
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    change ‖(probeRemovalWeight m k : ℂ) * f k i‖ ≤
      ‖((A^m*B : ℝ) : ℂ) * (W • f k i)‖
    rw [norm_mul, norm_mul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (probeRemovalWeight_nonneg m k), Real.norm_of_nonneg hW,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg hA _) hB), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hDom k) (norm_nonneg _)
  · filter_upwards [hf.1.2] with k hk
    exact screen_smul (probeRemovalWeight m k : ℂ) hk

/-- Dilation multiplies the natural one-leg weight by at most the
square root of the physical scale. -/
theorem probeRemoval_dilated_bound {L : ℝ} (hL : 1 ≤ L) (m : ℕ)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp (probeRemovalWeight m) f)) :
    Amplitude (weightAmp (probeRemovalWeight m) (dilate L f)) ∧
      normAmp (weightAmp (probeRemovalWeight m) (dilate L f)) ≤
        Real.sqrt L * normAmp (weightAmp (probeRemovalWeight m) f) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hScale (k : Space3) : probeRemovalWeight m k ≤ Real.sqrt L * probeRemovalWeight m (L • k) := by
    have hN : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL₀.le]
    have hw₁ : 1 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hL₀.le).2 (by simpa using hL)
    have hq : 0 ≤ ‖k‖^(-1/2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hRoot : Real.sqrt L * L^(-1/2 : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL₀, show (1/2 : ℝ) + (-1/2) = 0 by ring,
        Real.rpow_zero]
    have hRem : removalWeight k ≤ Real.sqrt L * removalWeight (L • k) := by
      rw [removalWeight, removalWeight, hN, Real.mul_rpow hL₀.le (norm_nonneg _), mul_add,
        mul_one, ← mul_assoc, hRoot, one_mul]
      exact add_le_add hw₁ le_rfl
    unfold probeRemovalWeight
    rw [mul_left_comm]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by
      rw [hN]
      exact add_le_add le_rfl (le_mul_of_one_le_left (norm_nonneg _) hL)) _) hRem
      (removalWeight_nonneg _) (by positivity)
  let F := weightAmp (probeRemovalWeight m) (dilate L f)
  let G := (Real.sqrt L : ℂ) • dilate L (weightAmp (probeRemovalWeight m) f)
  have hDil := dilate_valid hL₀ hf
  have hG := amplitude_smul (Real.sqrt L : ℂ) (dilate_valid hL₀ hw)
  have hDom (k : Space3) (i : Component) : ‖F k i‖ ≤ ‖G k i‖ := by
    simp only [F, G, weightAmp, dilate, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (probeRemovalWeight_nonneg m k),
      Real.norm_of_nonneg (probeRemovalWeight_nonneg m (L • k)),
      Real.norm_of_nonneg (Real.sqrt_nonneg L)]
    calc
      _ ≤ (Real.sqrt L * probeRemovalWeight m (L • k)) *
          (‖L ^ (3/2 : ℝ)‖ * ‖f (L • k) i‖) :=
        mul_le_mul_of_nonneg_right (hScale k) (by positivity)
      _ = _ := by ring
  have hF : Amplitude F := by
    refine ⟨fun i => (hG.1 i).mono ?_ (ae_of_all _ fun k => hDom k i), ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp
        (measurable_probeRemovalWeight m)).aestronglyMeasurable.mul (hDil.1 i).aestronglyMeasurable
    · filter_upwards [hDil.2] with k hk
      exact screen_smul (probeRemovalWeight m k : ℂ) hk
  refine ⟨hF, (normAmp_le_of_component_le hF hG hDom).trans_eq ?_⟩
  rw [← ampLp_norm hG, ampLp_smul _ (dilate_valid hL₀ hw), norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg L), ampLp_norm (dilate_valid hL₀ hw)]
  simp only [normAmp, dilate_pair hL₀]

end QG.Scalar.Fields
