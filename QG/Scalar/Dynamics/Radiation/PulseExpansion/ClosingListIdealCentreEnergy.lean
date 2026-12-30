import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice
import QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

/-! Passage from a laboratory pulse centre to its unscaled energy coordinate. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem idealCentre_energy_weight (c : Constants) (m : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {f : Amp} (hf : Amplitude f)
    (hfSupp : ∀ k, R < ‖k‖ → f k = 0) :
    ScalarModel.X m (toEnergy c f) ∧
      xNorm m (toEnergy c f) ≤ (1+c.hbar)*(1+R)^(m+1)*normAmp f := by
  let I : Set Space3 := {k | ‖k‖ ≤ R}
  let W (k : Space3) := bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
  have hI : MeasurableSet I := measurableSet_le measurable_norm measurable_const
  have hW : Measurable W := by dsimp only [W, bracket]; fun_prop
  have hInd : I.indicator f = f := by
    funext k
    by_cases hk : k ∈ I
    · exact indicator_of_mem hk f
    · rw [indicator_of_notMem hk, hfSupp k (lt_of_not_ge hk)]
  have hEq : xWeight m (toEnergy c f) = weightAmp W f := by
    funext k
    change bracket k ^ m • (Real.sqrt (c.hbar * ‖k‖) • f k) =
      (bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)) • f k
    rw [smul_smul]
  have hSqrt (t : ℝ) (ht : 0 ≤ t) : Real.sqrt t ≤ 1+t :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg t]⟩
  have hbar := c.quantum
  have hWeight (k : Space3) (hk : k ∈ I) : |W k| ≤ (1+c.hbar)*(1+R)^(m+1) := by
    have hkR : ‖k‖ ≤ R := hk
    have hBracket₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
    have hBracket : bracket k ≤ 1+R := by
      unfold bracket
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      nlinarith [pow_le_pow_left₀ (norm_nonneg k) hkR 2]
    dsimp only [W]
    rw [abs_of_nonneg (by positivity), Real.sqrt_mul c.quantum.le, pow_succ]
    calc
      _ ≤ (1+R)^m * ((1+c.hbar)*(1+R)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m)
          (mul_le_mul (hSqrt _ c.quantum.le)
            ((hSqrt _ (norm_nonneg k)).trans (add_le_add_right hkR 1))
            (Real.sqrt_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have h := pulse_weight_indicator hf hI hW
    (show 0 ≤ (1+c.hbar)*(1+R)^(m+1) by positivity) hWeight
  simpa only [hInd, ScalarModel.X, xNorm, hEq] using h

private theorem idealCentre_pull_upper {q : ℕ} {L : ℝ} (hL : 0 < L)
    {f : Amp} (hSupp : ∀ k ∉ pulseRegion L q, f k = 0)
    (k : Space3) (hk : pulseWidth L^q < ‖k‖) :
    (L⁻¹ • dilate L⁻¹ f) k = 0 := by
  have hOff : L⁻¹ • k ∉ pulseRegion L q := by
    intro hp
    have hUpper : ‖L⁻¹ • k‖ ≤ pulseWidth L^q/L := hp.2
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, ← div_eq_inv_mul] at hUpper
    exact (not_le_of_gt hk) ((div_le_div_iff_of_pos_right hL).mp hUpper)
  funext a
  simp [dilate, hSupp _ hOff]

/-- Inverting the laboratory scale on a pulse annulus recovers the same
pointwise displacement label and bounds each unscaled energy moment. -/
theorem idealCentre_energy (c : Constants) (q : ℕ) {L : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (hSupp : ∀ k ∉ pulseRegion L q, f k = 0) :
    let y := toEnergy c (L⁻¹ • dilate L⁻¹ f)
    SmoothEnergy y ∧ Amplitude (toAmp c y) ∧
      L • toAmp c y = dilate L⁻¹ f ∧
      ∀ m, xNorm m y ≤ (1+c.hbar)*(1+pulseWidth L^q)^(m+1)/L * normAmp f := by
  let R := pulseWidth L^q
  let g := L⁻¹ • dilate L⁻¹ f
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hInv := inv_pos.mpr hL₀
  have hR : 0 < R := pow_pos (zero_lt_one.trans_le (pulseWidth_one hL)) _
  have hd : Amplitude (dilate L⁻¹ f) := dilate_valid hInv hf
  have hg : Amplitude g := line_valid hd _
  have hgZero (k : Space3) (hk : L⁻¹ • k ∉ pulseRegion L q) : g k = 0 := by
    funext a
    simp [g, dilate, hSupp _ hk]
  have hgSupp (k : Space3) (hk : R < ‖k‖) : g k = 0 := idealCentre_pull_upper hL₀ hSupp k hk
  have hgAtZero : g 0 = 0 := by
    apply hgZero
    simp only [smul_zero]
    intro hp
    have hLower : 1 / (L*R) ≤ ‖(0 : Space3)‖ := hp.1
    exact (not_le_of_gt (one_div_pos.mpr (mul_pos hL₀ hR))) (by simpa only [norm_zero] using hLower)
  have hRecover : toAmp c (toEnergy c g) = g := by
    funext k
    by_cases hk : k = 0
    · subst k
      simp [toAmp, toEnergy, weightedAmp, hgAtZero]
    · have hs : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
      change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • (Real.sqrt (c.hbar * ‖k‖) • g k) = g k
      rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  change SmoothEnergy (toEnergy c g) ∧ Amplitude (toAmp c (toEnergy c g)) ∧
    L • toAmp c (toEnergy c g) = dilate L⁻¹ f ∧ _
  rw [hRecover]
  refine ⟨fun m => (idealCentre_energy_weight c m hR.le hg hgSupp).1, hg, ?_, ?_⟩
  · dsimp only [g]
    rw [smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
  · intro m
    refine (idealCentre_energy_weight c m hR.le hg hgSupp).2.trans_eq ?_
    dsimp only [g, R]
    rw [normAmp_smul_real hd hInv.le, normAmp_dilate hInv, div_eq_mul_inv]
    ring

end QG.Scalar.Dynamics.Radiation
