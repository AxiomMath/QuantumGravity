import QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingShift
import QG.Scalar.Measurements.Area.Modular.AreaWickComovingRate
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels
import QG.Scalar.Laboratory.Communication.Controllers.JointOrdinary
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference

/-! The physical Weyl comparison on the original first joint graph. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Boson.Removal Recognition Spectral Fields
open private areaWick_plainWeight_le_labelWeight from QG.Scalar.Measurements.Area.Modular.AreaWickComovingJointDisplacement
open private areaWick_xWeight_cost areaWick_logSqrt_le from QG.Scalar.Measurements.Area.Modular.AreaWickComovingRate

set_option autoImplicit false

private theorem wick_action_norm_sub_le {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    (Q : WickForm) (t : ℝ) {u y : H.E} (hy : Graph (Q.stoneSpectrum S B).operator u y) :
    ‖Q.action S B t u - u‖ ≤ |t| * ‖y‖ := by
  let date (s : ℝ) := t * s
  let w (s : ℝ) := Q.action S B (date s) u
  let dw (s : ℝ) := t • (Complex.I • Q.action S B (date s) y)
  have hDate (s : ℝ) : HasDerivAt date t s := by
    simpa [date] using (hasDerivAt_id s).const_mul t
  have hDeriv (s : ℝ) : HasDerivAt w (dw s) s :=
    (stoneAlong (Q.stone_action S B) hy (date s)).2.scomp s (hDate s)
  have hNorm (s : ℝ) : ‖dw s‖ ≤ |t| * ‖y‖ := by
    simp only [dw, norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      le_refl]
  simpa only [w, date, mul_one, mul_zero, Q.action_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ => (hDeriv s).hasDerivWithinAt)
      (fun s _ => hNorm s)

/-- The actual physical Weyl on a dilated label and the ordinary Weyl
on the original label differ by order `(1 + log L)^5 / L` on every
first-order joint graph vector. The label budget enters at degree three. -/
theorem comoving_weyl_rowDifference {H : Hilbert} {c : Constants} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) :
    ∃ C > (0 : ℝ), ∀ {L M : ℝ}, 1 ≤ L → 1 ≤ M → ∀ {f : Amp}, Amplitude f →
      WeightedLabel f → (∀ m : ℕ, m ≤ 5 → normAmp (weightAmp (labelWeight m) f) ≤ M) →
      RowDifference (S.jointEnergy c.hbar 1) (S.scaling L) 1
        (C * M^3 * ((1 + Real.log L)^5 / L))
        (unitaryOp (A.W S B (dilate L f))) (unitaryOp (S.displacement f)) := by
  let E := S.jointEnergy c.hbar 1
  have hE := S.jointScale c.quantum zero_le_one
  obtain ⟨CQ, hCQ, hQuadratic⟩ := QG.Scalar.Laboratory.areaWick_quadratic_graphControl A S B c.quantum hE
  obtain ⟨CR, hCR, hScalar⟩ := QG.Scalar.Laboratory.areaWick_scalar_half_shift_bound A
  obtain ⟨CD, hCD, hDisp⟩ := jointWeyl_power_polynomial S c.quantum 1
  let t := -1 / c.hbar
  have ht : 0 < |t| := abs_pos.mpr (div_ne_zero (by norm_num) c.quantum.ne')
  refine ⟨|t| * (CQ 0 * (4 * CD) + 8 * CR), by positivity [hCQ 0], ?_⟩
  intro L M hL hM f hf hW hBudget v b hv
  let Δ := (1 + Real.log L)^5 / L
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity [Real.log_nonneg hL]
  have hM0 := zero_le_one.trans hM
  have hLpos := zero_lt_one.trans_le hL
  let d := shift (dilate L f)
  let Q := (A.form d).quadraticPart.pullback (dilationFrame hLpos)
  let r := (A.form d).r / 4
  let g := (1/2 : ℂ) • f
  let u := S.displacement g v
  have hg : Amplitude g := amplitude_smul _ hf
  have hgW : WeightedLabel g := hW.smul _
  have hPlain : Amplitude (weightAmp (jointLabelWeight 3) g) ∧
      normAmp (weightAmp (jointLabelWeight 3) g) ≤ M := by
    have hw : weightAmp (labelWeight 3) g = (1/2 : ℂ) • weightAmp (labelWeight 3) f := by
      funext k
      exact smul_comm (labelWeight 3 k : ℂ) (1/2 : ℂ) (f k)
    have hHalf : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num [norm_div]
    have hNorm : normAmp (weightAmp (labelWeight 3) g) ≤ M := by
      rw [hw, ← ampLp_norm (amplitude_smul _ (hW 3)), ampLp_smul _ (hW 3),
        norm_smul, ampLp_norm (hW 3), hHalf]
      exact (mul_le_mul_of_nonneg_left (hBudget 3 (by decide)) (by norm_num)).trans
        (by linarith)
    obtain ⟨hw', hNorm'⟩ := areaWick_plainWeight_le_labelWeight hg 3 (hgW 3)
    have hWeight : jointLabelWeight 3 = fun k => (‖k‖ + 1)^3 := by
      funext k
      rw [jointLabelWeight, add_comm]
    rw [hWeight]
    exact ⟨hw', hNorm'.trans hNorm⟩
  obtain ⟨z, hz, hb⟩ := hv
  have hVnorm : ‖v‖ ≤ b := by
    obtain ⟨w, hw, hN⟩ := powerMono hE.nonnegative (by norm_num : (0 : ℝ) ≤ (1 : ℕ)) hz
    rw [powerZero] at hw
    exact (hw ▸ hN).trans hb
  have hUnorm : ‖u‖ ≤ b := (LinearIsometryEquiv.norm_map (S.displacement g) v).trans_le hVnorm
  have hHalfPrice : E.graphBound 1 u (4 * CD * M^2 * b) := by
    obtain ⟨w, hw, hN⟩ := hDisp hg (hgW 2) hPlain.1 hz
    refine ⟨w, by simpa only [Nat.cast_one] using hw, hN.trans ?_⟩
    have hN' : 1 + normAmp (weightAmp (jointLabelWeight 3) g) ≤ 2 * M := by
      linarith [hPlain.2]
    have hAmp : 0 ≤ normAmp (weightAmp (jointLabelWeight 3) g) := Real.sqrt_nonneg _
    have hS := pow_le_pow_left₀ (by positivity) hN' 2
    simp only [pow_one]
    calc
      _ ≤ CD * (2 * M)^2 * b :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS hCD.le) hb (norm_nonneg z) (by positivity)
      _ = _ := by ring
  let K (m : ℕ) := CQ m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) / L *
    normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)
  have hQ : Q.GraphControl S B E K := hQuadratic hL hf hW
  have hK : K 0 ≤ CQ 0 * M * Δ := by
    have hΛ := areaWick_logSqrt_le hL (by decide : 7 ≤ 10)
    have hBase := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ (hCQ 0).le) hLpos.le
    dsimp only [K]
    norm_num only
    refine (mul_le_mul hBase (hBudget 3 (by decide)) (Real.sqrt_nonneg _)
      (by positivity [hCQ 0, Real.log_nonneg hL])).trans_eq ?_
    dsimp only [Δ]
    ring
  obtain ⟨T, _, _, hT, _, _, hGraph, _⟩ := hQ 0
  obtain ⟨w, hw, hWnorm⟩ := hHalfPrice
  have hGen : Graph (Q.stoneSpectrum S B).operator u (T w) := by
    rw [(graphInverse_iff hE.nonnegative 1 u w).mp (by simpa only [Nat.cast_one] using hw)]
    exact hGraph w
  have hFlow : ‖Q.action S B t u - u‖ ≤ |t| * ((CQ 0 * M * Δ) * (4 * CD * M^2 * b)) := by
    apply (wick_action_norm_sub_le S B Q t hGen).trans
    exact mul_le_mul_of_nonneg_left
      ((T.le_opNorm w).trans (mul_le_mul (hT.trans hK) hWnorm (norm_nonneg _) (by positivity [hCQ 0])))
      (abs_nonneg _)
  obtain ⟨haW, haP⟩ := QG.Scalar.Laboratory.areaWick_comoving_shift_labelWeight hLpos hf 2 (hW 2)
  obtain ⟨hX, hXnorm⟩ := areaWick_xWeight_cost
    (dilate_valid (inv_pos.mpr hLpos) (frameRep_real d).1) haW
  have hXnorm' : normAmp (xWeight 2 (dilate L⁻¹ (frameRep d))) ≤ 2 * M :=
    hXnorm.trans (haP.trans (mul_le_mul_of_nonneg_left (hBudget 2 (by decide)) (by norm_num)))
  have hFplain : normAmp f ≤ M := by
    have h := (areaWick_plainWeight_le_labelWeight hf 0 (hW 0)).2
    have heq : weightAmp (fun k : Space3 => (‖k‖ + 1)^0) f = f := by
      funext k i
      simp [weightAmp]
    rw [heq] at h
    exact h.trans (hBudget 0 (by decide))
  have hD : ‖d‖ ≤ 2 * M := by
    have hNorm : normAmp (dilate L f) = normAmp f := by
      unfold normAmp
      rw [dilate_pair hLpos]
    exact (shift_bound (dilate_valid hLpos hf)).trans
      (by rw [hNorm]; exact mul_le_mul_of_nonneg_left hFplain (by norm_num))
  have hr : |r| ≤ 8 * CR * M^3 * Δ := by
    have hΛ := areaWick_logSqrt_le hL (by decide : 5 ≤ 10)
    have hBase := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hCR.le) hLpos.le
    refine (hScalar hL d hX).trans ?_
    calc
      _ ≤ CR * (1 + Real.log L)^5 / L * (2 * M) * (2 * M)^2 :=
        mul_le_mul (mul_le_mul hBase hXnorm' (Real.sqrt_nonneg _) (by positivity [Real.log_nonneg hL]))
          (pow_le_pow_left₀ (norm_nonneg _) hD 2) (sq_nonneg _) (by positivity [Real.log_nonneg hL])
      _ = _ := by dsimp only [Δ]; ring
  let γ := wave t r
  have hγ : ‖γ - 1‖ ≤ |t| * (8 * CR * M^3 * Δ) := by
    have h := wave_sub_bound t r 0
    simp only [wave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
  change ‖A.W S B (dilate L f) (S.scaling L v) - S.scaling L (S.displacement f v)‖ ≤ _
  rw [← (S.scaling L).symm.norm_map, comoving_weyl_half_shift A S B hLpos hf v]
  change ‖S.displacement g (γ • Q.action S B t u - u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, show γ • Q.action S B t u - u =
    γ • (Q.action S B t u - u) + (γ - 1) • u by simp only [smul_sub, sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, show ‖γ‖ = 1 from waveNorm t r, one_mul]
  calc
    _ ≤ |t| * ((CQ 0 * M * Δ) * (4 * CD * M^2 * b)) +
        (|t| * (8 * CR * M^3 * Δ)) * b :=
      add_le_add hFlow (mul_le_mul hγ hUnorm (norm_nonneg _) (by positivity))
    _ = _ := by ring

end QG.Scalar.Measurements.Laboratory
