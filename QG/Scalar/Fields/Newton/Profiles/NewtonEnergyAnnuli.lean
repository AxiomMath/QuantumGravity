import QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
import QG.Scalar.Fields.Newton.Profiles.NewtonWindowBands
import QG.Boson.AmpSpace
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

/-! Energy-coordinate closeness supplies the total energy band and the
three occupation bands for the radial pulse test. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open QG.Canonical.RadialDelay (legEnergy)
open scoped ComplexConjugate
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false

private theorem window_weight_pair (w : Space3 → ℝ) (g : Amp) :
    (pairAmp g (weightAmp w g)).re = ∫ k, w k * ScalarModel.sq g k := by
  have hPoint (k : Space3) :
      (∑ j, conj (g k j) * weightAmp w g k j) = ((w k * ScalarModel.sq g k : ℝ) : ℂ) := by
    simp only [weightAmp, ScalarModel.sq, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [pairAmp, hPoint, integral_complex_ofReal, Complex.ofReal_re]

private theorem energy_annuli_density_norm (v : Amp) (hv : Amplitude v) :
    (∫ k, ScalarModel.sq v k) = normAmp v ^ 2 := by
  have h := window_weight_pair (fun _ => 1) v
  have hOne : weightAmp (fun _ => 1) v = v := by
    funext k j
    simp [weightAmp, Pi.smul_apply]
  rw [hOne, pair_norm_sq hv, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [one_mul] using h.symm

/-- Energy-coordinate convergence to a nonzero amplitude gives uniform
energy and occupation margins for the three-interval radial test. -/
theorem newton_energy_annuli (c : Constants) {p : Amp} (hp : Amplitude p)
    (hpNorm : 0 < normAmp p) :
    ∃ (I : Fin 3 → Set ℝ) (b C r : ℝ), 0 < b ∧ 0 < C ∧ 0 < r ∧
      (∀ i, MeasurableSet (I i)) ∧
      (∀ i, ∀ u ∈ I i, b ≤ u) ∧
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) ∧
      (∀ g : Amp, Amplitude g →
        Amplitude (toEnergy c g) → normAmp (toEnergy c g - p) ≤ r →
        let a (i : Option (Fin 3)) := (pairAmp g (weightAmp (newtonWindowWeight c I i) g)).re
        2 * b ≤ a none ∧ a none + b ≤ C ∧ ∀ i, 2 * b ≤ a (some i)) := by
  classical
  have hFreq (k : Space3) : 0 ≤ c.hbar * ‖k‖ := mul_nonneg c.quantum.le (norm_nonneg k)
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let χ (k : Space3) := (Real.sqrt (1 + c.hbar * ‖k‖))⁻¹
  have hχ : Measurable χ := by
    dsimp [χ]
    fun_prop
  have hχPos (k : Space3) : 0 < χ k :=
    inv_pos.2 (Real.sqrt_pos.2 (by linarith [hFreq k]))
  have hχBound (k : Space3) : |χ k| ≤ 1 := by
    rw [abs_of_pos (hχPos k)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_add_of_nonneg_right (hFreq k)))
  have hχFreq (k : Space3) : χ k ^ 2 * (c.hbar * ‖k‖) ≤ 1 := by
    dsimp only [χ]
    rw [inv_pow, Real.sq_sqrt (by linarith [hFreq k]), inv_mul_eq_div]
    exact (div_le_iff₀ (by linarith [hFreq k])).2 (by linarith)
  let p' := weightedAmp p χ
  have hp' : Amplitude p' := weighted_amp_of_bound hp hχ zero_le_one hχBound
  have hp'Norm : 0 < normAmp p' := by
    by_contra! hZero
    have hNorm : ‖ampLp p'‖ = 0 :=
      le_antisymm ((ampLp_norm hp').trans_le hZero) (norm_nonneg _)
    have hRep := frameRep_ampLp hp'
    rw [norm_eq_zero.mp hNorm] at hRep
    have hAE : p =ᵐ[volume] (0 : Amp) := by
      filter_upwards [hRep.symm.trans realFrame_rep_zero] with k hk
      change χ k • p k = 0 at hk
      exact (smul_eq_zero.mp hk).resolve_left (hχPos k).ne'
    have hNormZero : normAmp p = 0 := by
      rw [← ampLp_norm hp, ampLp_congr hp zero_amplitude hAE, ampLp_zero, norm_zero]
    exact hpNorm.ne' hNormZero
  obtain ⟨I, d, hd, hI, hEnergy, hGap, hCount⟩ := newton_annulus_stability c hp' hp'Norm
  let N := normAmp p
  let r := min d (N / 2)
  let b := min d ((N / 2) ^ 2 / (2 * c.mass))
  let C := (N + r) ^ 2 / c.mass + b
  have hr : 0 < r := lt_min hd (half_pos hpNorm)
  have hb : 0 < b := lt_min hd
    (div_pos (pow_pos (half_pos hpNorm) _) (mul_pos (by norm_num) hMass))
  have hbd : b ≤ d := min_le_left _ _
  have hrHalf : r ≤ N / 2 := min_le_right _ _
  refine ⟨I, b, C, r, hb, add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hMass.le) hb,
    hr, hI, fun i u hu => hbd.trans (hEnergy i u hu),
    fun i j hij u hu v hv => hbd.trans (hGap i j hij u hu v hv), ?_⟩
  intro g hg hy hNear a
  let y := toEnergy c g
  let q := weightedAmp y χ
  have hq : Amplitude q := weighted_amp_of_bound hy hχ zero_le_one hχBound
  have hqNear : normAmp (q - p') ≤ d := by
    have hDiff : q - p' = weightedAmp (y - p) χ := by
      funext k
      exact (smul_sub (χ k) (y k) (p k)).symm
    rw [hDiff]
    have hContraction := normAmp_weighted_le (amplitude_sub hy hp) hχ zero_le_one hχBound
    exact (hContraction.trans_eq (one_mul _)).trans (hNear.trans (min_le_left _ _))
  have hTri : |normAmp y - N| ≤ r := by
    change |normAmp y - normAmp p| ≤ r
    refine le_trans ?_ hNear
    rw [← ampLp_norm hy, ← ampLp_norm hp, ← ampLp_norm (amplitude_sub hy hp), ampLp_sub hy hp]
    exact abs_norm_sub_norm_le _ _
  have hSq (k : Space3) : ScalarModel.sq y k = (c.hbar * ‖k‖) * ScalarModel.sq g k := by
    simp only [y, toEnergy, weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hFreq k), Finset.mul_sum]
  have hSqQ (k : Space3) : ScalarModel.sq q k ≤ ScalarModel.sq g k := by
    calc
      _ = χ k ^ 2 * ScalarModel.sq y k := by
        simp only [q, ScalarModel.sq, weightedAmp, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (hχPos k).le, mul_pow, Finset.mul_sum]
      _ = (χ k ^ 2 * (c.hbar * ‖k‖)) * ScalarModel.sq g k := by rw [hSq]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hχFreq k)
        (Finset.sum_nonneg fun j _ => sq_nonneg ‖g k j‖)).trans_eq (one_mul _)
  have hEnergyRead : a none = normAmp y ^ 2 / c.mass := by
    change (pairAmp g (weightAmp (legEnergy c) g)).re = _
    rw [window_weight_pair]
    calc
      _ = ∫ k, ScalarModel.sq y k / c.mass := by
        apply integral_congr_ae
        refine ae_of_all _ fun k => ?_
        change legEnergy c k * ScalarModel.sq g k = ScalarModel.sq y k / c.mass
        rw [hSq, legEnergy]
        ring
      _ = _ := by rw [integral_div, energy_annuli_density_norm _ hy]
  refine ⟨?_, ?_, ?_⟩
  · have hLower : N / 2 ≤ normAmp y := by linarith [(abs_le.mp hTri).1]
    have hbEnergy : b ≤ (N / 2) ^ 2 / (2 * c.mass) := min_le_right _ _
    rw [hEnergyRead]
    apply (le_div_iff₀ hMass).2
    have hb' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hMass)).1 hbEnergy
    have hLowerSq := pow_le_pow_left₀ (half_pos hpNorm).le hLower 2
    nlinarith only [hb', hLowerSq]
  · have hUpper : normAmp y ≤ N + r := by linarith [(abs_le.mp hTri).2]
    rw [hEnergyRead]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hUpper 2) hMass.le) _
  · intro i
    have hE : Measurable (legEnergy c) := by
      change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
      fun_prop
    let S := legEnergy c ⁻¹' I i
    have hS : MeasurableSet S := hE (hI i)
    have hRead (v : Amp) :
        (pairAmp v (weightAmp (newtonWindowWeight c I (some i)) v)).re =
          ∫ k in S, ScalarModel.sq v k := by
      rw [window_weight_pair, ← integral_indicator hS]
      exact integral_congr_ae (ae_of_all _ fun k => by
        by_cases hk : legEnergy c k ∈ I i <;> simp [newtonWindowWeight, S, hk])
    have hIntegrable (v : Amp) (hv : Amplitude v) : Integrable (ScalarModel.sq v) volume :=
      integrable_finsetSum _ fun j _ => sqInt (hv.1 j)
    have hMonotone :
        (pairAmp q (weightAmp (newtonWindowWeight c I (some i)) q)).re ≤ a (some i) := by
      change _ ≤ (pairAmp g (weightAmp (newtonWindowWeight c I (some i)) g)).re
      rw [hRead, hRead]
      exact integral_mono (hIntegrable q hq).restrict (hIntegrable g hg).restrict hSqQ
    exact (mul_le_mul_of_nonneg_left hbd zero_le_two).trans
      ((hCount q hq hqNear i).trans hMonotone)

end QG.Scalar.Fields
