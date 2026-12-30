import QG.Scalar.Laboratory.Newton.Densities.NewtonPositionLow

/-! A bounded position multiplier on a low-frequency physical wave. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open private weakHilbert weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- A position multiplier with the stated scaled L² cost gains `u * ℓ`
below its inverse length. The tapered Fourier contraction covers the other regime. -/
theorem newton_position_gain : ∃ C > (0 : ℝ), ∀ {u ℓ B : ℝ},
    0 < u → 1 ≤ ℓ → 0 ≤ B → ∀ (f : Space3 → ℝ), Measurable f → (∀ b, |f b| ≤ B) →
      ∀ hf : MemLp f 2 volume, ‖hf.toLp f‖ ≤ B * (ℓ * Real.sqrt ℓ) →
        ∀ {θ : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1) {v : Amp},
          X 2 v → (∀ k : Space3, u ≤ ‖k‖ → v k = 0) →
          ‖trialEinsteinCenterMultiply f
            (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert (newtonPoint v)))‖ ≤
              (u / max u ℓ⁻¹) * (C * B * normAmp v) := by
  obtain ⟨K, hK, hLow⟩ := newton_position_low
  let C := max 1 K
  have hC₀ : 1 ≤ C := le_max_left _ _
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨C, zero_lt_one.trans_le hC₀, ?_⟩
  intro u ℓ B hu hℓ hB f hmeas hSize hf hVolume θ hθ hθ₁ v hv hs
  let U := trialEinsteinTaperedPosition hθ hθ₁
  let p := U (weakHilbert (newtonPoint v))
  let w := trialEinsteinCenterMultiply f p
  have hm : MemLp (fun b => f b • p b) 2 volume :=
    (Lp.memLp p).of_le_mul (hmeas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable p))
      (Eventually.of_forall fun b => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hSize b) (norm_nonneg _))
  have hw : ⇑w =ᵐ[volume] fun b => f b • p b := by
    simpa only [w, trialEinsteinCenterMultiply, dite_eq_left hm] using hm.coeFn_toLp
  have hε : 0 ≤ normAmp v := Real.sqrt_nonneg _
  change ‖w‖ ≤ _
  by_cases hSmall : u ≤ ℓ⁻¹
  · have hP : ‖w‖ ≤ (K * (u * Real.sqrt u) * normAmp v) * ‖hf.toLp f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hw, hf.coeFn_toLp, hLow hu hθ hθ₁ hv hs] with b hb hfb hp
      rw [hb, hfb, norm_smul, mul_comm ‖f b‖]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hℓ' : 0 < ℓ := zero_lt_one.trans_le hℓ
    have hProduct : u * ℓ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hSmall hℓ'.le).trans_eq (inv_mul_cancel₀ hℓ'.ne')
    have hScale : (u * Real.sqrt u) * (ℓ * Real.sqrt ℓ) ≤ u / ℓ⁻¹ := by
      rw [div_inv_eq_mul]
      calc
        _ = (u * ℓ) * Real.sqrt (u * ℓ) := by rw [Real.sqrt_mul hu.le]; ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr hProduct)
    rw [max_eq_right hSmall]
    calc
      _ ≤ (K * (u * Real.sqrt u) * normAmp v) * (B * (ℓ * Real.sqrt ℓ)) :=
        hP.trans (mul_le_mul_of_nonneg_left hVolume (by positivity))
      _ = ((u * Real.sqrt u) * (ℓ * Real.sqrt ℓ)) * (K * B * normAmp v) := by ring
      _ ≤ (u / ℓ⁻¹) * (C * B * normAmp v) :=
        mul_le_mul hScale (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC hB) hε)
          (by positivity) (by positivity)
  · have hLarge : ℓ⁻¹ ≤ u := le_of_not_ge hSmall
    have hp : ‖p‖ ≤ normAmp v := by
      have hOp : ‖U‖ ≤ 1 := trialEinsteinTaperedPosition_norm hθ hθ₁
      have hHilbert : ‖weakHilbert (newtonPoint v)‖ = normAmp v := by
        rw [newton_point_eq hv, ← weakNorm_physical hv]
        rfl
      apply (U.le_opNorm _).trans
      rw [hHilbert]
      exact (mul_le_mul_of_nonneg_right hOp hε).trans_eq (one_mul _)
    have hW : ‖w‖ ≤ B * ‖p‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hw] with b hb
      rw [hb, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hSize b) (norm_nonneg _)
    rw [max_eq_left hLarge, div_self hu.ne', one_mul]
    exact (hW.trans (mul_le_mul_of_nonneg_left hp hB)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hC₀) hε)

end QG.Scalar.Laboratory
