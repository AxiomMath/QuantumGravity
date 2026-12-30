import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocal

/-! Linear one-particle and bilinear two-particle tests for the ordinary velocity. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open private idealColourPower_one_add idealColourPower_smul idealColourPolar_smul
  idealColourPower_wave idealColourPower_other idealColourPolar_wave from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_comm idealColourPolar_smul_right from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem idealColourPolar_add_left (S : Sectors H) {a b X : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (hX : Amplitude X) :
    idealColourPolar S (a+b) X = idealColourPolar S a X + idealColourPolar S b X := by
  apply S.ext
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [idealColourPolar_wave S 2 (a+b) X, idealColourPolar_wave S 2 a X,
      idealColourPolar_wave S 2 b X, S.wave_add 2 (idealColourPolar S a X) (idealColourPolar S b X),
      idealColourPower_wave S 2 (amplitude_add (amplitude_add ha hb) hX),
      idealColourPower_wave S 2 (amplitude_add ha hb), idealColourPower_wave S 2 hX,
      idealColourPower_wave S 2 (amplitude_add ha hX), idealColourPower_wave S 2 ha,
      idealColourPower_wave S 2 (amplitude_add hb hX), idealColourPower_wave S 2 hb]
      with p hABX hAX hBX hSum h1 h2 h3 h4 h5 h6 h7
    rw [hABX, hSum, Pi.add_apply, hAX, hBX, h1, h2, h3, h4, h5, h6, h7]
    funext i
    simp only [exponentialSector, Fin.prod_univ_two, Pi.sub_apply, Pi.add_apply]
    ring
  · filter_upwards [idealColourPolar_wave S n (a+b) X, idealColourPolar_wave S n a X,
      idealColourPolar_wave S n b X, S.wave_add n (idealColourPolar S a X) (idealColourPolar S b X),
      idealColourPower_other S hn (a+b+X), idealColourPower_other S hn (a+b),
      idealColourPower_other S hn X, idealColourPower_other S hn (a+X), idealColourPower_other S hn a,
      idealColourPower_other S hn (b+X), idealColourPower_other S hn b]
      with p hABX hAX hBX hSum h1 h2 h3 h4 h5 h6 h7
    rw [hABX, hSum, Pi.add_apply, hAX, hBX, h1, h2, h3, h4, h5, h6, h7]
    simp

private theorem idealColourPolar_add_right (S : Sectors H) {a b X : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (hX : Amplitude X) :
    idealColourPolar S X (a+b) = idealColourPolar S X a + idealColourPolar S X b := by
  rw [idealColourPolar_comm S X, idealColourPolar_add_left S ha hb hX,
    idealColourPolar_comm S a, idealColourPolar_comm S b]

private theorem idealColourPower_norm_one (S : Sectors H) {f : Amp} (hf : Amplitude f) :
    ‖datedGapPower S 1 f‖ = normAmp f := by
  have h := datedGapPower_inner S 1 hf hf
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, exponential_inner, pair_norm_sq hf] at h
  have hPos : 0 ≤ normAmp f := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (norm_nonneg _) hPos).mp
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_pow, pow_one, Nat.factorial_one, Nat.cast_one, div_one] using h

private theorem idealColourPower_norm_two (S : Sectors H) {f : Amp} (hf : Amplitude f) :
    ‖datedGapPower S 2 f‖ ≤ (normAmp f)^2 := by
  have h := datedGapPower_inner S 2 hf hf
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, exponential_inner, pair_norm_sq hf] at h
  have h' : ‖datedGapPower S 2 f‖^2 = ((normAmp f)^2)^2 / 2 := by
    apply Complex.ofReal_injective
    simpa using h
  exact (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (by nlinarith [sq_nonneg ((normAmp f)^2)])

private theorem idealColourPolar_two (S : Sectors H) {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) :
    (2 : ℂ) • idealColourPolar S a X = datedGapPower S 2 (a+X) - datedGapPower S 2 (a-X) := by
  have h₁ : datedGapPower S 2 (a+X) = datedGapPower S 2 a + datedGapPower S 2 X + idealColourPolar S a X := by
    unfold idealColourPolar
    abel
  have h₂ : datedGapPower S 2 (a-X) = datedGapPower S 2 a + datedGapPower S 2 X - idealColourPolar S a X := by
    have hp := idealColourPower_smul S (-1 : ℂ) 2 hX
    have hq := idealColourPolar_smul_right S (-1 : ℂ) ha hX
    rw [neg_one_smul, show (-1 : ℂ)^2 = 1 by norm_num, one_smul] at hp
    rw [neg_one_smul, neg_one_smul] at hq
    calc
      _ = datedGapPower S 2 a + datedGapPower S 2 (-X) + idealColourPolar S a (-X) := by
        rw [sub_eq_add_neg a X]
        unfold idealColourPolar
        abel
      _ = _ := by rw [hp, hq, sub_eq_add_neg]
  rw [h₁, h₂, two_smul]
  abel

private theorem idealColourAmp_ae_zero {a : Amp} (ha : Amplitude a) (h : normAmp a = 0) :
    a =ᵐ[volume] 0 := by
  have h' : ampLp a = 0 := norm_eq_zero.mp ((ampLp_norm ha).trans h)
  exact (frameRep_ampLp ha).symm.trans (h' ▸ realFrame_rep_zero)

private theorem idealColourPolar_zero_left (S : Sectors H) {a X : Amp}
    (ha : Amplitude a) (hX : Amplitude X) (h : normAmp a = 0) : idealColourPolar S a X = 0 := by
  have haZ := idealColourAmp_ae_zero ha h
  have hAdd : a+X =ᵐ[volume] X := (haZ.add EventuallyEq.rfl).trans (Eventually.of_forall fun _ => zero_add _)
  have hVac : datedGapPower S 2 (0 : Amp) = 0 := by
    have hp := idealColourPower_smul S (0 : ℂ) 2 zero_amplitude
    simpa only [zero_smul, zero_pow (by decide : 2 ≠ 0)] using hp
  unfold idealColourPolar datedGapPower at *
  rw [S.expVec_congr (amplitude_add ha hX) hX hAdd, S.expVec_congr ha zero_amplitude haZ, hVac,
    sub_zero, sub_self]

/-- The two-particle polarization has its product bound in the original amplitude norms. -/
theorem idealColourPolar_norm (S : Sectors H) {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) :
    ‖idealColourPolar S a X‖ ≤ 2 * normAmp a * normAmp X := by
  have hRaw {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      ‖idealColourPolar S f g‖ ≤ normAmp f ^ 2 + normAmp g ^ 2 := by
    have hPar := parallelogram_law_with_norm ℂ (ampLp f) (ampLp g)
    rw [← ampLp_add hf hg, ← ampLp_sub hf hg, ampLp_norm (amplitude_add hf hg),
      ampLp_norm (amplitude_sub hf hg), ampLp_norm hf, ampLp_norm hg] at hPar
    have hBound := (norm_sub_le (datedGapPower S 2 (f+g)) (datedGapPower S 2 (f-g))).trans
      (add_le_add (idealColourPower_norm_two S (amplitude_add hf hg))
        (idealColourPower_norm_two S (amplitude_sub hf hg)))
    rw [← idealColourPolar_two S hf hg, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hBound
    linarith
  by_cases ha₀ : normAmp a = 0
  · rw [idealColourPolar_zero_left S ha hX ha₀, ha₀]
    simp
  by_cases hX₀ : normAmp X = 0
  · rw [idealColourPolar_comm S a, idealColourPolar_zero_left S hX ha hX₀, hX₀]
    simp
  have haPos : 0 < normAmp a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha₀)
  have hXPos : 0 < normAmp X := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hX₀)
  let t := normAmp X / normAmp a
  have ht : 0 < t := div_pos hXPos haPos
  have hta : t * normAmp a = normAmp X := div_mul_cancel₀ _ ha₀
  have htaNorm : normAmp ((t : ℂ) • a) = normAmp X := by
    rw [← ampLp_norm (amplitude_smul _ ha), ampLp_smul (t : ℂ) ha, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht.le, ampLp_norm ha, hta]
  have hTest := hRaw (amplitude_smul (t : ℂ) ha) hX
  rw [idealColourPolar_smul S _ ha hX, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg ht.le, htaNorm] at hTest
  apply le_of_mul_le_mul_left _ ht
  calc
    _ ≤ normAmp X ^ 2 + normAmp X ^ 2 := hTest
    _ = 2*(t*normAmp a)*normAmp X := by rw [hta]; ring
    _ = t * (2 * normAmp a * normAmp X) := by ring

end QG.Scalar.Dynamics.Radiation
