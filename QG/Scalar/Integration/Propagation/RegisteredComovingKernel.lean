import QG.Scalar.Integration.Propagation.RegisteredComovingTest
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedKernel

/-! Volume V · Comparison. Retain the actual shear support when pulling the two free legs
back to the receiver frame. The homogeneous momentum-plane factor has exactly one inverse
length. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Removal Fields
open private radius_ratio from QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem scale_min {L : ℝ} (hL : 0 < L) (k : Shell 3) :
    responseMinRadius (fun i => L⁻¹ • k i) = L⁻¹ * responseMinRadius k := by
  simp only [responseMinRadius, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
    mul_min_of_nonneg _ _ (inv_nonneg.mpr hL.le)]

private theorem scale_ratio {L : ℝ} (hL : 0 < L) (k : Shell 3) (hk : ∑ i, k i = 0)
    (hn : ∀ i, L⁻¹ • k i ≠ 0) :
    let q := fun i => L⁻¹ • k i
    L ^ (-3/2:ℝ) * ((∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖)) ≤
      (3 * Real.sqrt 2 / L) / Real.sqrt (responseMinRadius k) := by
  intro q
  have hq : ∑ i, q i = 0 := by simp only [q, ← Finset.smul_sum, hk, smul_zero]
  have hs : L ^ (-3/2:ℝ) = L⁻¹ * (Real.sqrt L)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL.le,
      show (-3/2 : ℝ) = -1 + -(1/2) by ring, Real.rpow_add hL, Real.rpow_neg_one]
  refine (mul_le_mul_of_nonneg_left (radius_ratio hq hn) (by positivity :
    0 ≤ L ^ (-3/2:ℝ))).trans_eq ?_
  rw [scale_min hL k, Real.sqrt_mul (inv_nonneg.mpr hL.le), Real.sqrt_inv, hs]
  have hh := (Real.sqrt_pos.mpr hL).ne'
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- The two weighted estimates use one presentation of the three-leg
form. No frequency restriction is made on the contracted label. -/
theorem kernel {c : Constants} (E : Shear c) :
    ∃ C > (0:ℝ), ∀ {L : ℝ} (hL : 0 < L), ∃ K : Spins 3 → Shell 3 → ℂ,
      (∀ i, Measurable (K i)) ∧
      (∀ i k, (∑ j, k j = 0) →
        ‖K i k‖ ≤ C / L / Real.sqrt (responseMinRadius k)) ∧
      (∀ i k, K i k ≠ 0 → ∃ t, AtScale k (scaleCost L) t) ∧
      ∀ d u v : realFrameSpace, (E.form d).B (dilationFrame hL u) (dilationFrame hL v) =
        ∑ i : Spins 3, (∫ p, firstLeg (i 0) (K i) (dilate L⁻¹ (frameRep d)) p *
          frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re := by
  obtain ⟨J, K, hJ, hK, _, hRatio, _, hZero, hEval⟩ := rareReturn_supported_shear E
  refine ⟨3 * J * (3 * Real.sqrt 2), by positivity, ?_⟩
  intro L hL
  let K₀ (i : Spins 3) (k : Shell 3) := (3 : ℂ) * K k i
  let K₁ (i : Spins 3) := rareReturn_dilatedShell L (K₀ i)
  have live (i : Spins 3) (k : Shell 3) (h : K₁ i k ≠ 0) :
      E.cut.weight (fun j => L⁻¹ • k j) ≠ 0 := by
    intro hz
    exact h (by simp [K₁, rareReturn_dilatedShell, K₀, hZero _ _ hz])
  refine ⟨K₁, fun i => rareReturn_dilatedShell_measurable L (measurable_const.mul (hK i)),
    ?_, fun i k h => atScale hL E.cut k (live i k h), ?_⟩
  · intro i k hk
    by_cases h : K₁ i k = 0
    · rw [h, norm_zero]
      positivity
    let q := fun j => L⁻¹ • k j
    have hr := scale_ratio hL k hk (weight_small E.cut q (live i k h)).2
    change ‖((L ^ (-3/2:ℝ) : ℝ) : ℂ) * ((3:ℂ) * K q i)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRatio q i)
      (by norm_num : (0:ℝ) ≤ 3)) (Real.rpow_nonneg hL.le (-3/2))).trans ?_
    calc
      _ = (3*J) * (L ^ (-3/2:ℝ) * ((∑ j, ‖q j‖) / Real.sqrt (∏ j, ‖q j‖))) := by ring
      _ ≤ (3*J) * ((3*Real.sqrt 2/L) / Real.sqrt (responseMinRadius k)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  · intro d u v
    rw [E.form_B, hEval, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← rareReturn_dilated_pair_symbol hL (K₀ i) (i 0) (i 1) (i 2) (frameRep d) u v]
    have he : (∫ p, spinTriple (i 0) (i 1) (i 2) (K₀ i) (frameRep d)
        (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p) =
        (3 : ℂ) * ∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => K k i) (frameRep d)
        (frameRep (dilationFrame hL u)) (frameRep (dilationFrame hL v)) p := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by simp only [spinTriple, K₀, mul_assoc]
    rw [he]
    simp [Complex.mul_re]

end QG.Scalar.Integration.RegisteredQuiet
