import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe

/-! Recover every polynomial label weight from a screened, band-limited
amplitude given at one fixed weight. -/

noncomputable section

open Filter MeasureTheory Set Metric

namespace QG.Scalar.Fields

open ScalarModel Boson
open private faceGreen_weight_bounded from QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe

set_option autoImplicit false

private def arcDecodeWeight (n : ℕ) (B : ℝ) : Space3 → ℝ :=
  (closedBall 0 B).indicator (fun p => (labelWeight n p)⁻¹)

private def arcLabelMultiplier (n k : ℕ) (B : ℝ) (p : Space3) : ℝ :=
  labelWeight k p * arcDecodeWeight n B p

private theorem arcLabelWeight_ge_one (n : ℕ) (p : Space3) : 1 ≤ labelWeight n p := by
  unfold labelWeight
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg p) _))

private theorem arcDecodeWeight_measurable (n : ℕ) (B : ℝ) :
    Measurable (arcDecodeWeight n B) :=
  (LabelBounds.measurable_labelWeight n).inv.indicator measurableSet_closedBall

private theorem arcDecodeWeight_bound (n : ℕ) (B : ℝ) (p : Space3) :
    |arcDecodeWeight n B p| ≤ 1 := by
  unfold arcDecodeWeight
  by_cases hp : p ∈ closedBall (0 : Space3) B
  · have h := arcLabelWeight_ge_one n p
    rw [indicator_of_mem hp, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
    exact inv_le_one_of_one_le₀ h
  · rw [indicator_of_notMem hp, abs_zero]
    exact zero_le_one

private theorem arcDecodeWeight_cancel (n : ℕ) {B : ℝ} {p : Space3}
    (hp : p ∈ closedBall 0 B) : arcDecodeWeight n B p * labelWeight n p = 1 := by
  rw [arcDecodeWeight, indicator_of_mem hp,
    inv_mul_cancel₀ (zero_lt_one.trans_le (arcLabelWeight_ge_one n p)).ne']

private theorem arcLabelMultiplier_bound (n k : ℕ) {B : ℝ} (hB : 0 < B) (p : Space3) :
    |arcLabelMultiplier n k B p| ≤ (1 + B)^k := by
  unfold arcLabelMultiplier arcDecodeWeight
  by_cases hp : p ∈ closedBall (0 : Space3) B
  · have hpB : ‖p‖ ≤ B := by simpa only [mem_closedBall, dist_zero_right] using hp
    have hInfrared : 0 < 1 + ‖p‖ ^ (-3 / 4 : ℝ) := by positivity
    rw [indicator_of_mem hp, ← div_eq_mul_inv, labelWeight, labelWeight,
      mul_div_mul_right _ _ hInfrared.ne', abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) (one_le_pow₀ (by simp))).trans
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hpB 1) _)
  · rw [indicator_of_notMem hp, mul_zero, abs_zero]
    positivity

private theorem arcLabelMultiplier_self_bound (n : ℕ) (B : ℝ) (p : Space3) :
    |arcLabelMultiplier n n B p| ≤ 1 := by
  by_cases hp : p ∈ closedBall (0 : Space3) B
  · rw [arcLabelMultiplier, mul_comm, arcDecodeWeight_cancel n hp, abs_one]
  · rw [arcLabelMultiplier, arcDecodeWeight, indicator_of_notMem hp, mul_zero, abs_zero]
    exact zero_le_one

private theorem arcMultiplier_budget {w : Space3 → ℝ} (hw : Measurable w)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ p, |w p| ≤ C) (u : screenSpace) :
    Amplitude (weightAmp w (frameRep u)) ∧
      ‖ampLp (weightAmp w (frameRep u))‖ ≤ C * ‖u‖ := by
  obtain ⟨hValid, hNorm⟩ := faceGreen_weight_bounded hw hC hBound (screen_valid u)
  refine ⟨hValid, ?_⟩
  change ‖ampLp (weightAmp w (frameRep u))‖ ≤ C * ‖(u : RealFrameAmbient)‖
  rw [← ampLp_norm (screen_valid u), screen_rep] at hNorm
  rwa [ampLp_norm hValid]

private def arcMultiplierMap (w : Space3 → ℝ) (C : ℝ)
    (h : ∀ u : screenSpace, Amplitude (weightAmp w (frameRep u)) ∧
      ‖ampLp (weightAmp w (frameRep u))‖ ≤ C * ‖u‖) :
    screenSpace →L[ℝ] RealFrameAmbient := by
  let M : screenSpace →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun u => ampLp (weightAmp w (frameRep u))
      map_add' := fun u v => by
        rw [← ampLp_add (h u).1 (h v).1]
        apply ampLp_congr (h (u + v)).1 (amplitude_add (h u).1 (h v).1)
        filter_upwards [frameRep_add (u : RealFrameAmbient) (v : RealFrameAmbient)] with p hp
        simp only [weightAmp, Pi.add_apply, Submodule.coe_add, hp, smul_add]
      map_smul' := fun a u => by
        change ampLp (weightAmp w (frameRep (a • u : screenSpace))) =
          (a : ℂ) • ampLp (weightAmp w (frameRep u))
        rw [← ampLp_smul (a : ℂ) (h u).1]
        apply ampLp_congr (h (a • u)).1 (amplitude_smul (a : ℂ) (h u).1)
        filter_upwards [frameRep_smul (a : ℂ) (u : RealFrameAmbient)] with p hp
        change (w p : ℂ) • frameRep ((a : ℂ) • (u : RealFrameAmbient)) p = _
        simp only [weightAmp, Pi.smul_apply, hp, smul_comm (w p : ℂ) (a : ℂ)] }
  exact M.mkContinuous C (fun u => (h u).2)

/-- On the closed momentum ball of radius `B`, recover all weighted
representatives from the order-`n` representative. The decoder is
contractive in the order-`n` norm. -/
theorem newton_arc_decode (n : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ (D : screenSpace → Amp) (T : ℕ → screenSpace →L[ℝ] RealFrameAmbient),
      D 0 = 0 ∧
      (∀ u, Amplitude (D u)) ∧
      (∀ k u, Amplitude (weightAmp (labelWeight k) (D u)) ∧
        ampLp (weightAmp (labelWeight k) (D u)) = T k u) ∧
      (∀ u v, normAmp (weightAmp (labelWeight n) (D u - D v)) ≤ ‖u - v‖) ∧
      (∀ (u : screenSpace) (g : Amp), Amplitude g →
        (∀ k, Amplitude (weightAmp (labelWeight k) g)) →
        (∀ᵐ p ∂volume, B < ‖p‖ → g p = 0) →
        (u : RealFrameAmbient) = ampLp (weightAmp (labelWeight n) g) →
        ∀ k, T k u = ampLp (weightAmp (labelWeight k) g)) := by
  classical
  let D (u : screenSpace) : Amp :=
    if u = 0 then 0 else weightAmp (arcDecodeWeight n B) (frameRep u)
  have hD0 : D 0 = 0 := ite_eq_left rfl
  have hDNonzero {u : screenSpace} (hu : u ≠ 0) :
      D u = weightAmp (arcDecodeWeight n B) (frameRep u) := ite_eq_right hu
  have hD (u : screenSpace) : Amplitude (D u) := by
    by_cases hu : u = 0
    · rw [hu, hD0]
      exact zero_amplitude
    · rw [hDNonzero hu]
      exact (arcMultiplier_budget (arcDecodeWeight_measurable n B) zero_le_one
        (arcDecodeWeight_bound n B) u).1
  have hMult (k : ℕ) : Measurable (arcLabelMultiplier n k B) :=
    (LabelBounds.measurable_labelWeight k).mul (arcDecodeWeight_measurable n B)
  have hBudget (k : ℕ) := arcMultiplier_budget (hMult k)
    (show 0 ≤ (1 + B)^k by positivity) (arcLabelMultiplier_bound n k hB)
  let T (k : ℕ) : screenSpace →L[ℝ] RealFrameAmbient :=
    arcMultiplierMap (arcLabelMultiplier n k B) ((1 + B)^k) (hBudget k)
  have hT (k : ℕ) (u : screenSpace) :
      T k u = ampLp (weightAmp (arcLabelMultiplier n k B) (frameRep u)) := rfl
  have hWeighted (k : ℕ) (u : screenSpace) :
      Amplitude (weightAmp (labelWeight k) (D u)) ∧
        ampLp (weightAmp (labelWeight k) (D u)) = T k u := by
    by_cases hu : u = 0
    · subst u
      rw [hD0, map_zero]
      have he : weightAmp (labelWeight k) 0 = 0 := by
        funext p
        exact smul_zero _
      rw [he, ampLp_zero]
      exact ⟨zero_amplitude, rfl⟩
    · have he : weightAmp (labelWeight k) (D u) =
          weightAmp (arcLabelMultiplier n k B) (frameRep u) := by
        rw [hDNonzero hu]
        funext p
        simp only [weightAmp, arcLabelMultiplier, Complex.ofReal_mul, mul_smul]
      rw [he, hT]
      exact ⟨(hBudget k u).1, rfl⟩
  refine ⟨D, T, hD0, hD, hWeighted, ?_, ?_⟩
  · intro u v
    obtain ⟨hu, hTu⟩ := hWeighted n u
    obtain ⟨hv, hTv⟩ := hWeighted n v
    rw [weightAmp_sub, ← ampLp_norm (amplitude_sub hu hv), ampLp_sub hu hv,
      hTu, hTv, ← map_sub, hT]
    simpa only [one_mul] using
      (arcMultiplier_budget (hMult n) zero_le_one (arcLabelMultiplier_self_bound n B) (u - v)).2
  · intro u g _ hg hSupport hu k
    rw [hT]
    apply ampLp_congr (hBudget k u).1 (hg k)
    have hRep : frameRep u =ᵐ[volume] weightAmp (labelWeight n) g := by
      rw [hu]
      exact frameRep_ampLp (hg n)
    filter_upwards [hRep, hSupport] with p hp hOutside
    by_cases hBall : p ∈ closedBall (0 : Space3) B
    · simp only [weightAmp, hp, arcLabelMultiplier, smul_smul, ← Complex.ofReal_mul,
        mul_assoc, arcDecodeWeight_cancel n hBall, mul_one]
    · have hgt : B < ‖p‖ := lt_of_not_ge (fun h => hBall (by simpa using h))
      simp only [weightAmp, hp, hOutside hgt, smul_zero]

end QG.Scalar.Fields
