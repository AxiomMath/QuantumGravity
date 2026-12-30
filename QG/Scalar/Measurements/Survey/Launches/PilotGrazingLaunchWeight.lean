import QG.Scalar.Geometry.Flow.AmplitudeCore

/-! The real launch plane inherits the inverse-energy and weighted bounds of its generator. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem launchWeight_real_smul (a : ℝ) (f : Amp) :
    a • f = (a : ℂ) • f := by
  funext k d
  exact Complex.coe_smul a (f k d)

private theorem launchWeight_smul {f : Amp} (hf : Amplitude f) (a : ℝ) :
    Amplitude (a • f) ∧ normAmp (a • f) = |a| * normAmp f := by
  rw [launchWeight_real_smul]
  have ha := amplitude_smul (a : ℂ) hf
  exact ⟨ha, by rw [← ampLp_norm ha, ampLp_smul _ hf, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, ampLp_norm hf]⟩

private theorem launchWeight_add {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    normAmp (f+g) ≤ normAmp f + normAmp g := by
  rw [← ampLp_norm (amplitude_add hf hg), ampLp_add hf hg, ← ampLp_norm hf, ← ampLp_norm hg]
  exact norm_add_le _ _

private theorem launchWeight_combo {z : Amp} (hz : Amplitude z) (a h : ℝ) :
    Amplitude (a • z + h • realMate z) ∧
      normAmp (a • z + h • realMate z) ≤ (|a|+|h|)*normAmp z := by
  obtain ⟨ha, hna⟩ := launchWeight_smul hz a
  obtain ⟨hh, hnh⟩ := launchWeight_smul (mate_valid hz) h
  have hm : normAmp (realMate z) = normAmp z := by simp [normAmp, mate_pair]
  exact ⟨amplitude_add ha hh, (launchWeight_add ha hh).trans_eq (by rw [hna, hnh, hm, add_mul])⟩

private theorem launchWeight_even_combo (w : Space3 → ℝ) (hw : ∀ k, w (-k) = w k)
    (z : Amp) (a h : ℝ) :
    weightedAmp (a • z + h • realMate z) w =
      a • weightedAmp z w + h • realMate (weightedAmp z w) := by
  funext k d
  simp only [weightedAmp, realMate, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    map_mul, Complex.conj_ofReal, hw]
  ring

private theorem launchWeight_weighted_toAmp (c : Constants) (b : ℝ) (z : Amp) :
    weightedAmp (toAmp c z) (fun k => 1+b*‖k‖) =
      toAmp c z + (b/c.hbar) • toEnergy c z := by
  funext k
  simp only [toAmp, toEnergy, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_smul, ← add_smul]
  congr 1
  by_cases hk : k = 0
  · simp [hk]
  · let s := Real.sqrt (c.hbar * ‖k‖)
    have hs : s ≠ 0 := (Real.sqrt_pos_of_pos (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
    have hsq : s^2 = c.hbar * ‖k‖ := Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))
    have hProd : (b/c.hbar)*s*s = b*‖k‖ := by
      rw [mul_assoc, ← pow_two, hsq]
      field_simp [c.quantum.ne']
    change (1+b*‖k‖)*s⁻¹ = s⁻¹+(b/c.hbar)*s
    apply mul_right_cancel₀ hs
    rw [mul_assoc, inv_mul_cancel₀ hs, mul_one, add_mul, inv_mul_cancel₀ hs, hProd]

private theorem launchWeight_norm_sq {z : Amp} (hz : Amplitude z) :
    (∫ k, ScalarModel.sq z k) = normAmp z ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← pair_norm_sq hz, ← integral_complex_ofReal]
  apply integral_congr_ae
  exact .of_forall fun k => by
    simp only [ScalarModel.sq, Complex.ofReal_sum, Complex.conj_mul', ← Complex.ofReal_pow]

private theorem launchWeight_energy (c : Constants) {l R : ℝ} (hl : 1 ≤ l) (hR : 0 ≤ R)
    {z : Amp} (hz : SmoothEnergy z) (hAmp : Amplitude z)
    (hBound : ∀ d, (∫ v, ((1+‖v‖/l^2) * ‖z v d‖)^2) ≤ R^2) :
    Amplitude (toEnergy c z) ∧
      normAmp (toEnergy c z) ≤ (Real.sqrt (c.hbar * (Fintype.card Component : ℝ)) * R)*l := by
  let u (k : Space3) := 1 + ‖k‖/l^2
  let D := Real.sqrt c.hbar * l
  let E := Real.sqrt (c.hbar * (Fintype.card Component : ℝ)) * R
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hL : 1 ≤ l^2 := one_le_pow₀ hl
  have hu (k : Space3) : 1 ≤ u k := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by positivity))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have huMeas : Measurable u := by dsimp [u]; fun_prop
  have hMeas (d : Component) : AEStronglyMeasurable (fun k => u k * ‖z k d‖) volume :=
    huMeas.aestronglyMeasurable.mul (hAmp.1 d).aestronglyMeasurable.norm
  have hMem (d : Component) : MemLp (fun k => u k * ‖z k d‖) 2 volume := by
    refine (((hz 1).1 d).norm.const_mul 2).mono' (hMeas d) (.of_forall fun k => ?_)
    have hbSq : bracket k ^ 2 = 1+‖k‖^2 := Real.sq_sqrt (by positivity)
    have hbOne : 1 ≤ bracket k := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (show 0 ≤ bracket k from Real.sqrt_nonneg _)
      rw [hbSq]
      nlinarith only [sq_nonneg ‖k‖]
    have hbNorm : ‖k‖ ≤ bracket k := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (show 0 ≤ bracket k from Real.sqrt_nonneg _)
      rw [hbSq]
      linarith
    have huLe : u k ≤ 2 * bracket k := by
      change 1 + ‖k‖/l^2 ≤ _
      linarith only [hbOne, hbNorm, div_le_self (norm_nonneg k) hL]
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (hu k)) (norm_nonneg _))]
    simp only [xWeight, weightedAmp, pow_one, Pi.smul_apply, norm_smul]
    rw [Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_right huLe (norm_nonneg _)).trans_eq (by ring)
  have hPoint (k : Space3) (d : Component) :
      ‖toEnergy c z k d‖ ≤ D * (u k * ‖z k d‖) := by
    have hFreq : ‖k‖ ≤ l^2 * (u k)^2 := by
      have hFirst : ‖k‖ / l^2 ≤ u k := le_add_of_nonneg_left zero_le_one
      have hFirst' := (div_le_iff₀ (pow_pos hl₀ _)).mp hFirst
      rw [mul_comm] at hFirst'
      exact hFirst'.trans (mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans (hu k)) (hu k))
        (by positivity))
    have hRoot : Real.sqrt (c.hbar * ‖k‖) ≤ D * u k := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨mul_nonneg hD (zero_le_one.trans (hu k)), ?_⟩
      simpa only [D, mul_pow, Real.sq_sqrt c.quantum.le, mul_assoc] using
        mul_le_mul_of_nonneg_left hFreq c.quantum.le
    simp only [toEnergy, weightedAmp, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hRoot (norm_nonneg _)
  have hEnergy : Amplitude (toEnergy c z) := by
    refine ⟨fun d => ((hMem d).const_mul D).mono' ?_ (.of_forall fun k => hPoint k d),
      hAmp.2.mono fun k hk => screen_smul (Real.sqrt (c.hbar * ‖k‖) : ℂ) hk⟩
    have hMultiplier : Continuous (fun k : Space3 => (Real.sqrt (c.hbar * ‖k‖) : ℂ)) := by fun_prop
    simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul]
    exact hMultiplier.aestronglyMeasurable.mul (hAmp.1 d).aestronglyMeasurable
  refine ⟨hEnergy, le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR) hl₀.le) ?_⟩
  rw [← launchWeight_norm_sq hEnergy]
  unfold ScalarModel.sq
  rw [integral_finsetSum _ (fun d _ => (hEnergy.1 d).integrable_norm_pow (by decide))]
  calc
    _ ≤ ∑ _ : Component, D^2 * R^2 := by
      apply Finset.sum_le_sum
      intro d _
      calc
        _ ≤ ∫ k, D^2 * (u k * ‖z k d‖)^2 := by
          apply integral_mono ((hEnergy.1 d).integrable_norm_pow (by decide))
            (((memLp_two_iff_integrable_sq (hMeas d)).mp (hMem d)).const_mul (D^2))
          intro k
          change ‖toEnergy c z k d‖^2 ≤ D^2*(u k*‖z k d‖)^2
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hPoint k d) 2
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hBound d) (sq_nonneg _)
    _ = (E*l)^2 := by
      simp only [D, E, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
        Real.sq_sqrt c.quantum.le, Real.sq_sqrt (mul_nonneg c.quantum.le (Nat.cast_nonneg _))]
      ring

/-- A launch and its reflected mate share the same inverse-energy and moment bounds. -/
theorem pilotGrazingLaunchWeight (c : Constants) {b S A R : ℝ} (hb : 0 < b)
    (hS : 1 ≤ S) (hA : 1 ≤ A) (hR : 1 ≤ R) :
    ∃ M ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {z : Amp}, AmpCore c z → Amplitude z → normAmp z = 1 →
    normAmp (toAmp c z) ≤ S*l⁻¹ →
    Amplitude (toAmp c (toAmp c z)) → normAmp (toAmp c (toAmp c z)) ≤ S*(l⁻¹)^2 →
    (∀ d, (∫ v, ((1+‖v‖/l^2) * ‖z v d‖)^2) ≤ R^2) →
    ∀ a h : ℝ, |a| + |h| ≤ A*l →
    let f := a • z + h • realMate z
    AmpCore c f ∧ normAmp f ≤ M*l ∧ normAmp (toAmp c f) ≤ M ∧
    Amplitude (toAmp c (toAmp c f)) ∧ normAmp (toAmp c (toAmp c f)) ≤ M*l⁻¹ ∧
    Amplitude (weightedAmp (toAmp c f) (fun v => 1+b*‖v‖)) ∧
    normAmp (weightedAmp (toAmp c f) (fun v => 1+b*‖v‖)) ≤ M*l^2 := by
  let E := Real.sqrt (c.hbar * (Fintype.card Component : ℝ)) * R
  let F := S + (b/c.hbar)*E
  let M := A*F
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hR)
  have hSF : S ≤ F := le_add_of_nonneg_right (mul_nonneg (div_nonneg hb.le c.quantum.le) hE)
  have hF : 1 ≤ F := hS.trans hSF
  have hAM : A ≤ M := le_mul_of_one_le_right hA₀ hF
  have hASM : A*S ≤ M := mul_le_mul_of_nonneg_left hSF hA₀
  refine ⟨M, hA.trans hAM, ?_⟩
  intro l hl z hz hAmp hzn hFirst hAmp₂ hSecond hMoment a h hSize
  dsimp only
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have ha₀ : 0 ≤ |a|+|h| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hEnergy := launchWeight_energy c hl (zero_le_one.trans hR) hz.1 hAmp hMoment
  let w (k : Space3) := 1+b*‖k‖
  have hWeighted : Amplitude (weightedAmp (toAmp c z) w) ∧
      normAmp (weightedAmp (toAmp c z) w) ≤ F*l := by
    rw [show weightedAmp (toAmp c z) w =
      toAmp c z + (b/c.hbar) • toEnergy c z from launchWeight_weighted_toAmp c b z]
    obtain ⟨hE, hnE⟩ := launchWeight_smul hEnergy.1 (b/c.hbar)
    refine ⟨amplitude_add hz.2 hE, (launchWeight_add hz.2 hE).trans ?_⟩
    rw [hnE, abs_of_nonneg (div_nonneg hb.le c.quantum.le)]
    calc
      _ ≤ S*l + (b/c.hbar)*(E*l) := add_le_add
        (hFirst.trans (mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hl).trans hl) hS₀))
        (mul_le_mul_of_nonneg_left hEnergy.2 (div_nonneg hb.le c.quantum.le))
      _ = F*l := by dsimp only [F]; ring
  have hSmooth : SmoothEnergy (a • z + h • realMate z) := by
    intro m
    rw [X, xWeight, launchWeight_even_combo _ (fun k => by simp [bracket])]
    exact (launchWeight_combo (hz.1 m) a h).1
  have hToAmp (y : Amp) : toAmp c (a • y + h • realMate y) =
      a • toAmp c y + h • realMate (toAmp c y) :=
    launchWeight_even_combo _ (fun k => by rw [norm_neg]) y a h
  have hPrincipal := launchWeight_combo hAmp a h
  have hInverse := launchWeight_combo hz.2 a h
  have hTwice := launchWeight_combo hAmp₂ a h
  refine ⟨⟨hSmooth, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hToAmp]
    exact hInverse.1
  · exact (hPrincipal.2.trans (by rw [hzn, mul_one]; exact hSize)).trans
      (mul_le_mul_of_nonneg_right hAM hl₀.le)
  · rw [hToAmp]
    calc
      _ ≤ (|a|+|h|)*(S*l⁻¹) := hInverse.2.trans (mul_le_mul_of_nonneg_left hFirst ha₀)
      _ ≤ (A*l)*(S*l⁻¹) := mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = A*S := by field_simp
      _ ≤ M := hASM
  · rw [hToAmp, hToAmp]
    exact hTwice.1
  · rw [hToAmp, hToAmp]
    calc
      _ ≤ (|a|+|h|)*(S*(l⁻¹)^2) := hTwice.2.trans (mul_le_mul_of_nonneg_left hSecond ha₀)
      _ ≤ (A*l)*(S*(l⁻¹)^2) := mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = (A*S)*l⁻¹ := by field_simp
      _ ≤ M*l⁻¹ := mul_le_mul_of_nonneg_right hASM (inv_nonneg.mpr hl₀.le)
  · rw [hToAmp]
    change Amplitude (weightedAmp (a • toAmp c z + h • realMate (toAmp c z)) w) ∧ _
    rw [launchWeight_even_combo w (fun k => by simp [w])]
    obtain ⟨hValid, hNorm⟩ := launchWeight_combo hWeighted.1 a h
    refine ⟨hValid, hNorm.trans ?_⟩
    calc
      _ ≤ (|a|+|h|)*(F*l) := mul_le_mul_of_nonneg_left hWeighted.2 ha₀
      _ ≤ (A*l)*(F*l) := mul_le_mul_of_nonneg_right hSize (mul_nonneg (zero_le_one.trans hF) hl₀.le)
      _ = M*l^2 := by dsimp only [M]; ring

end QG.Scalar.Measurements.Stations
