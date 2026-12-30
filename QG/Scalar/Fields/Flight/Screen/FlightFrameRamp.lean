import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.Stations.Waves.StationWaveGraphAxes

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false

open MeasureTheory
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option maxHeartbeats 800000 in
theorem flight_frame_ramp (c : Constants) {b R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) :
    ∃ C ≥ (1:ℝ), ∀ {T : Tangent}, StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
    ∀ {z f : Amp} {l ε : ℝ}, 1 ≤ l → 0 ≤ ε → Amplitude f → Amplitude z →
      let w := fun k : Space3 => (1+‖k‖/l^2)^1
      Amplitude (weightedAmp (f-z) w) → normAmp (weightedAmp (f-z) w) ≤ ε →
      normAmp (T.inverse f - T.inverse z) ≤ C * ε ∧
      Amplitude (toEnergy c (T.inverse f) - toEnergy c (T.inverse z)) ∧
      normAmp (toEnergy c (T.inverse f) - toEnergy c (T.inverse z)) ≤ C * (l^2 * ε) := by

  let D := Real.sqrt (c.hbar / b)
  let K := max 1 (D * (1 + b))
  have hK : 1 ≤ K := le_max_left _ _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R * K, one_le_mul_of_one_le_of_one_le hR hK, ?_⟩
  have hRatio {v : Amp} {a d : Space3 → ℝ} (h : Amplitude (weightedAmp v d))
      (ha : Measurable a) (hd : Measurable d) (hd₀ : ∀ k, 0 < d k)
      {B : ℝ} (hB : 0 ≤ B) (hDom : ∀ k, |a k| ≤ B * d k) :
      Amplitude (weightedAmp v a) ∧
        normAmp (weightedAmp v a) ≤ B * normAmp (weightedAmp v d) := by
    have hMeas : Measurable (fun k => a k / d k) := ha.div hd
    have hBound (k : Space3) : |a k / d k| ≤ B := by
      rw [abs_div, abs_of_pos (hd₀ k)]
      exact (div_le_iff₀ (hd₀ k)).2 (hDom k)
    have he : weightedAmp (weightedAmp v d) (fun k => a k / d k) = weightedAmp v a := by
      funext k
      simp only [weightedAmp, smul_smul, div_mul_cancel₀ _ (hd₀ k).ne']
    rw [← he]
    exact ⟨weighted_amp_of_bound h hMeas hB hBound, normAmp_weighted_le h hMeas hB hBound⟩
  intro T hT hInv z f l ε hl hε hf hz w hW hErr
  let d := f - z
  let W (k : Space3) := (1 + b * ‖k‖) ^ 1
  let U (k : Space3) := Real.sqrt (c.hbar * ‖k‖)
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hl₂ : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hB₀ : 0 ≤ (1 + b) * l ^ 2 := by positivity
  have hwMeas : Measurable w := by dsimp [w]; fun_prop
  have hWMeas : Measurable W := by dsimp [W]; fun_prop
  have hUMeas : Measurable U := by dsimp [U]; fun_prop
  have hw₁ (k : Space3) : 1 ≤ w k := by
    change (1 : ℝ) ≤ (1 + ‖k‖ / l ^ 2) ^ 1
    rw [pow_one]
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg k) (sq_nonneg l))
  have hW₁ (k : Space3) : 1 ≤ W k := by
    change (1 : ℝ) ≤ (1 + b * ‖k‖) ^ 1
    rw [pow_one]
    exact le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg k))
  have hw₀ (k : Space3) : 0 < w k := zero_lt_one.trans_le (hw₁ k)
  have hW₀ (k : Space3) : 0 < W k := zero_lt_one.trans_le (hW₁ k)
  have hd : Amplitude d := amplitude_sub hf hz
  have hdNorm : normAmp d ≤ ε := by
    have he : weightedAmp d (fun _ => (1 : ℝ)) = d := by
      funext k
      exact one_smul ℝ (d k)
    have h := (hRatio hW (a := fun _ => (1 : ℝ)) measurable_const hwMeas hw₀
      zero_le_one (fun k => by simpa only [abs_one, one_mul] using hw₁ k)).2
    rw [he, one_mul] at h
    exact h.trans hErr
  have hGraphBound (k : Space3) : |W k| ≤ ((1 + b) * l ^ 2) * w k := by
    rw [abs_of_pos (hW₀ k)]
    simp only [W, w, pow_one]
    have he : ((1 + b) * l ^ 2) * (1 + ‖k‖ / l ^ 2) = (1 + b) * (l ^ 2 + ‖k‖) := by
      field_simp [hl₀.ne']
    rw [he]
    nlinarith [norm_nonneg k, mul_nonneg hb.le (sq_nonneg l)]
  obtain ⟨hIn, hInNorm⟩ := hRatio hW hWMeas hwMeas hw₀ hB₀ hGraphBound
  obtain ⟨hOut, hOutNorm⟩ := hT.inverse 1 (by decide) (by decide) hd hIn
  have hEnergyBound (k : Space3) : |U k| ≤ D * W k := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hRoot : Real.sqrt (b * ‖k‖) ≤ 1 + b * ‖k‖ := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [mul_nonneg hb.le (norm_nonneg k), sq_nonneg (b * ‖k‖)]⟩
    calc
      U k = D * Real.sqrt (b * ‖k‖) := by
        dsimp only [U, D]
        rw [← Real.sqrt_mul (div_nonneg c.quantum.le hb.le)]
        congr 1
        field_simp [hb.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [W, pow_one] using hRoot) hD
  obtain ⟨hEnergy, hEnergyNorm⟩ := hRatio hOut hUMeas hWMeas hW₀ hD hEnergyBound
  have hSub := DifferenceProof.mapSub T.continuous.2 hf hz
  have hEnergySub : toEnergy c (T.inverse d) =ᵐ[volume]
      toEnergy c (T.inverse f) - toEnergy c (T.inverse z) := by
    refine hSub.mono fun k hk => ?_
    have he : T.inverse d k = T.inverse f k - T.inverse z k := hk
    simp only [toEnergy, weightedAmp, Pi.sub_apply, he, smul_sub]
  refine ⟨?_, amplitude_congr hEnergySub hEnergy, ?_⟩
  · calc
      _ = normAmp (T.inverse d) := (DifferenceProof.normCongr hSub).symm
      _ ≤ R * normAmp d := hInv.direct hd
      _ ≤ R * ε := mul_le_mul_of_nonneg_left hdNorm hR₀
      _ ≤ R * K * ε := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR₀ hK) hε
  · have hWeighted : normAmp (weightedAmp d W) ≤ ((1 + b) * l ^ 2) * ε :=
      hInNorm.trans (mul_le_mul_of_nonneg_left hErr hB₀)
    have hOutBound : normAmp (weightedAmp (T.inverse d) W) ≤ R * (((1 + b) * l ^ 2) * ε) :=
      hOutNorm.trans (mul_le_mul_of_nonneg_left hWeighted hR₀)
    calc
      _ = normAmp (toEnergy c (T.inverse d)) := (DifferenceProof.normCongr hEnergySub).symm
      _ ≤ D * normAmp (weightedAmp (T.inverse d) W) := hEnergyNorm
      _ ≤ D * (R * (((1 + b) * l ^ 2) * ε)) := mul_le_mul_of_nonneg_left hOutBound hD
      _ = (R * (D * (1 + b))) * (l ^ 2 * ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right 1 (D * (1 + b))) hR₀)
        (mul_nonneg (sq_nonneg l) hε)

end QG.Scalar.Fields
