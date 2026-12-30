import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCentreEnergy
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerCentre
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Uniform unscaled energy bounds for a centre with a fixed leading annulus. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private idealCentre_energy_weight idealCentre_pull_upper from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealCentreEnergy
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem idealCentre_width_bound :
    ∃ C : ℕ → ℝ, ∀ n, 1 ≤ C n ∧ ∀ L ≥ (1 : ℝ), pulseWidth L^n ≤ C n * L^(1/4 : ℝ) := by
  have h (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ L ≥ (1 : ℝ), pulseWidth L^n ≤ C * L^(1/4 : ℝ) := by
    have hRate : ∀ᶠ L : ℝ in atTop, pulseWidth L^n ≤ L^(1/4 : ℝ) :=
      ((pulseWidth_pow n) (1/4) (by norm_num)).mono fun L hL => by
        simpa only [id_eq, zero_add] using (le_abs_self _).trans hL
    obtain ⟨T, hT⟩ := eventually_atTop.mp hRate
    let T' := max 1 T
    have hT₁ : 1 ≤ T' := le_max_left _ _
    let C := pulseWidth T'^n
    have hC : 1 ≤ C := one_le_pow₀ (pulseWidth_one hT₁)
    refine ⟨C, hC, fun L hL => ?_⟩
    by_cases hLT : T' ≤ L
    · exact (hT L ((le_max_right _ _).trans hLT)).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hL) _) hC)
    · have hLog := Real.log_le_log (zero_lt_one.trans_le hL) (le_of_not_ge hLT)
      have hWidth : pulseWidth L ≤ pulseWidth T' := by unfold pulseWidth; linarith
      exact (pow_le_pow_left₀ (zero_le_one.trans (pulseWidth_one hL)) hWidth n).trans
        (le_mul_of_one_le_right (zero_le_one.trans hC) (Real.one_le_rpow hL (by norm_num)))
  choose C hC using h
  exact ⟨C, hC⟩

private theorem idealCentre_pull_difference {L : ℝ} (hL : 0 < L) (b : ℝ) (X f : Amp) :
    L⁻¹ • dilate L⁻¹ (X - b • (L • dilate L f)) = L⁻¹ • dilate L⁻¹ X - b • f := by
  have hSub (u v : Amp) : dilate L⁻¹ (u - v) = dilate L⁻¹ u - dilate L⁻¹ v := by
    funext k a
    simp only [dilate, Pi.sub_apply, mul_sub]
  have hSmul (a : ℝ) (u : Amp) : dilate L⁻¹ (a • u) = a • dilate L⁻¹ u := by
    simpa only [amp_real_smul] using dilate_smul_amp L⁻¹ (a : ℂ) u
  have hUndo : dilate L⁻¹ (dilate L f) = f := by
    simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) f
  have hCancel : L⁻¹ • (L • f) = f := by
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  rw [hSub, hSmul, hSmul, hUndo, smul_sub, smul_comm L⁻¹ b, hCancel]

/-- A bounded leading annulus and a subpower quadratic error give one
PulseCentre bound at all orders on a common dilation tail. -/
theorem idealCentre_pulse (c : Constants) (q : ℕ) {G : ℝ → ℝ}
    (hG : subpower atTop id G 0) {H D δ M : ℝ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hδ : 0 < δ) (hM : δ ≤ M) :
    ∃ A : ℕ → ℝ, ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧
      ∀ {b : ℝ}, L*b^2 ≤ D → ∀ {X : Amp}, Amplitude X →
        (∀ k ∉ pulseRegion L q, X k = 0) →
        (∃ f : Amp, Amplitude f ∧ normAmp f ≤ H ∧ (∀ k, ‖k‖ ∉ Icc δ M → f k = 0) ∧
          normAmp (X - b • (L • dilate L f)) ≤ |G L| * L*b^2) →
        PulseCentre c L A (toEnergy c (L⁻¹ • dilate L⁻¹ X)) := by
  obtain ⟨C, hC⟩ := idealCentre_width_bound
  have hM₀ : 0 ≤ M := hδ.le.trans hM
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hbar := c.quantum
  let K (m : ℕ) := (1+c.hbar)*(2+M)^(m+1)
  have hK (m : ℕ) : 0 ≤ K m := by dsimp only [K]; positivity
  let A (m : ℕ) := (K m * (Real.sqrt D * H + C (q*(m+1)) * D))^2
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hG (1/4) (by norm_num)] with L hL hGL
  refine ⟨hL, ?_⟩
  rintro b hb X hX hSupp ⟨f, hf, hfNorm, hfSupp, hErr⟩
  let R := pulseWidth L^q
  let g := L⁻¹ • dilate L⁻¹ X
  let r := g - b • f
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hInv := inv_pos.mpr hL₀
  have hR : 1 ≤ R := one_le_pow₀ (pulseWidth_one hL)
  have hLead : Amplitude (b • f) := line_valid hf b
  have hg : Amplitude g := line_valid (dilate_valid hInv hX) _
  have hr : Amplitude r := amplitude_sub hg hLead
  have hfZero (k : Space3) (hk : M < ‖k‖) : f k = 0 :=
    hfSupp k (fun h => (not_le_of_gt hk) h.2)
  have hLeadSupp (k : Space3) (hk : M < ‖k‖) : (b • f) k = 0 := by
    change b • f k = 0
    rw [hfZero k hk, smul_zero]
  have hrSupp (k : Space3) (hk : max R M < ‖k‖) : r k = 0 := by
    have hZero : g k = 0 := idealCentre_pull_upper hL₀ hSupp k ((le_max_left _ _).trans_lt hk)
    change g k - (b • f) k = 0
    rw [hZero, hLeadSupp k ((le_max_right _ _).trans_lt hk), sub_zero]
  have hrNorm : normAmp r ≤ |G L| * b^2 := by
    have hXDiff : Amplitude (X - b • (L • dilate L f)) :=
      amplitude_sub hX (line_valid (line_valid (dilate_valid hL₀ hf) L) b)
    change normAmp (L⁻¹ • dilate L⁻¹ X - b • f) ≤ _
    rw [← idealCentre_pull_difference hL₀, normAmp_smul_real (dilate_valid hInv hXDiff) hInv.le,
      normAmp_dilate hInv]
    exact (mul_le_mul_of_nonneg_left hErr hInv.le).trans_eq (by field_simp)
  obtain ⟨hy, hyAmp, _, _⟩ := idealCentre_energy c q hL hX hSupp
  refine ⟨hy, hyAmp, fun m => ?_⟩
  let n := q*(m+1)
  have hCn : 0 ≤ C n := zero_le_one.trans (hC n).1
  have hBound : 1+max R M ≤ (2+M)*R := by
    rw [add_max]
    apply max_le
    · nlinarith [mul_nonneg hM₀ (zero_le_one.trans hR)]
    · nlinarith [mul_nonneg (show 0 ≤ 2+M by positivity) (sub_nonneg.mpr hR)]
  have hLeadWeight := idealCentre_energy_weight c m hM₀ hLead hLeadSupp
  have hrWeight := idealCentre_energy_weight c m (zero_le_one.trans (hR.trans (le_max_left R M))) hr hrSupp
  have hLeading : xNorm m (toEnergy c (b • f)) ≤ K m * (|b| * H) := by
    refine hLeadWeight.2.trans ?_
    rw [amp_real_smul, normAmp_smul_eq hf, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity))
      (mul_le_mul_of_nonneg_left hfNorm (abs_nonneg b))
      (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hK m)
  have hResidual : xNorm m (toEnergy c r) ≤ K m * (R^(m+1) * (|G L| * b^2)) := by
    refine hrWeight.2.trans ?_
    calc
      _ ≤ (1+c.hbar)*((2+M)*R)^(m+1) * (|G L| * b^2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBound _) (by positivity))
          hrNorm (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by dsimp only [K]; rw [mul_pow]; ring
  have hSplit : g = b • f + r := by dsimp only [r]; abel
  have hWeightedSplit : xWeight m (toEnergy c g) =
      xWeight m (toEnergy c (b • f)) + xWeight m (toEnergy c r) := by
    conv_lhs => rw [hSplit]
    funext k
    simp only [xWeight, toEnergy, weightedAmp, Pi.add_apply, smul_add]
  have hNorm : xNorm m (toEnergy c g) ≤ K m * (|b| * H + R^(m+1)*(|G L| * b^2)) := by
    change normAmp (xWeight m (toEnergy c g)) ≤ _
    rw [hWeightedSplit]
    exact (normAmp_add_bound hLeadWeight.1 hrWeight.1).trans
      ((add_le_add hLeading hResidual).trans_eq (by ring))
  have hbSize : Real.sqrt L * |b| ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    simpa only [mul_pow, Real.sq_sqrt hL₀.le, sq_abs] using hb
  have hRRate : R^(m+1) ≤ C n * L^(1/4 : ℝ) := by
    simpa only [R, n, pow_mul] using (hC n).2 L hL
  have hGRate : |G L| ≤ L^(1/4 : ℝ) := by simpa only [id_eq, zero_add] using hGL
  have hPrice : Real.sqrt L * (R^(m+1) * |G L|) ≤ C n * L := calc
    _ ≤ Real.sqrt L * ((C n * L^(1/4 : ℝ)) * L^(1/4 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hRRate hGRate (abs_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
    _ = C n * (Real.sqrt L * (L^(1/4 : ℝ) * L^(1/4 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL₀, show (1/4 : ℝ) + 1/4 = 1/2 by norm_num,
        ← Real.sqrt_eq_rpow, ← pow_two, Real.sq_sqrt hL₀.le]
  have hMoment : Real.sqrt L * xNorm m (toEnergy c g) ≤
      K m * (Real.sqrt D*H + C n*D) := calc
    _ ≤ Real.sqrt L * (K m * (|b| * H + R^(m+1)*(|G L| * b^2))) :=
      mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)
    _ = K m * ((Real.sqrt L * |b|)*H + (Real.sqrt L*(R^(m+1) * |G L|))*b^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hbSize hH₀)
        ((mul_le_mul_of_nonneg_right hPrice (sq_nonneg b)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hb hCn))) (hK m)
  change L * xNorm m (toEnergy c g)^2 ≤ A m
  rw [← Real.sq_sqrt hL₀.le, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hMoment 2

end QG.Scalar.Dynamics.Radiation
