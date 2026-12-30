import QG.Approximation.Symbols.MetricTests
import QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe

/-! Total boundedness in the order-two label norm on a fixed annulus,
and contractive removal of the weight. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private faceGreen_weight_bounded from QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenProbe

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem labelWeight_unweight_dist (m : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (hwf : Amplitude (weightAmp (labelWeight m) f))
    (hwg : Amplitude (weightAmp (labelWeight m) g)) :
    dist (ampLp f) (ampLp g) ≤
      dist (ampLp (weightAmp (labelWeight m) f)) (ampLp (weightAmp (labelWeight m) g)) := by
  let p (k : Space3) := (labelWeight m k)⁻¹
  have hWeight (k : Space3) : 1 ≤ labelWeight m k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
  have hBound (k : Space3) : |p k| ≤ 1 := by
    have hk := hWeight k
    exact (abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hk))).trans_le
      (inv_le_one_of_one_le₀ hk)
  have hw : Amplitude (weightAmp (labelWeight m) (f - g)) := by
    rw [weightAmp_sub]
    exact amplitude_sub hwf hwg
  have hUndo : weightAmp p (weightAmp (labelWeight m) (f - g)) = f - g := by
    funext k
    change (p k : ℂ) • ((labelWeight m k : ℂ) • (f - g) k) = (f - g) k
    rw [smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (zero_lt_one.trans_le (hWeight k)).ne', Complex.ofReal_one, one_smul]
  have hp : Measurable p := (LabelBounds.measurable_labelWeight m).inv
  have h := (faceGreen_weight_bounded hp zero_le_one hBound hw).2
  rw [hUndo, one_mul] at h
  rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub hf hg, ← ampLp_sub hwf hwg,
    ← weightAmp_sub, ampLp_norm (amplitude_sub hf hg), ampLp_norm hw]
  exact h

/-- On a fixed closed annulus separated from zero, the order-two
label multiplier carries totally bounded families to totally bounded families. -/
theorem broad_compact_weight {C : Set RealFrameAmbient} (hC : TotallyBounded C)
    {a b : ℝ} (ha : 0 < a) :
    TotallyBounded {u : RealFrameAmbient | ∃ f : Amp, Amplitude f ∧
      Amplitude (weightAmp (labelWeight 2) f) ∧ ampLp f ∈ C ∧
      (∀ᵐ k ∂volume, ‖k‖ ∉ Icc a b → f k = 0) ∧ ampLp (weightAmp (labelWeight 2) f) = u} := by
  let J : Set Space3 := (norm : Space3 → ℝ) ⁻¹' Icc a b
  let p := J.indicator (labelWeight 2)
  let B := (1 + max b 0) ^ (2 : ℕ) * (1 + a ^ (-3 / 4 : ℝ))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hp : Measurable p :=
    (LabelBounds.measurable_labelWeight 2).indicator (measurable_norm measurableSet_Icc)
  have hBound (k : Space3) : |p k| ≤ B := by
    by_cases hk : k ∈ J
    · have hlo := Real.rpow_le_rpow_of_nonpos ha hk.1 (by norm_num : (-3 / 4 : ℝ) ≤ 0)
      have hhi : ‖k‖ ≤ max b 0 := hk.2.trans (le_max_left _ _)
      rw [show p k = labelWeight 2 k from indicator_of_mem hk _, labelWeight,
        abs_of_nonneg (by positivity)]
      exact mul_le_mul
        (pow_le_pow_left₀ (by positivity) (add_le_add_right hhi 1) 2)
        (add_le_add_right hlo 1) (by positivity) (by positivity)
    · rw [show p k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hB.le
  let S : Set Amp := {f | Amplitude f ∧ Amplitude (weightAmp (labelWeight 2) f) ∧
    ampLp f ∈ C ∧ ∀ᵐ k ∂volume, ‖k‖ ∉ Icc a b → f k = 0}
  let F (f : Amp) := ampLp (weightAmp (labelWeight 2) f)
  have hInput : TotallyBounded (ampLp '' S) := hC.subset <| by
    rintro _ ⟨f, hf, rfl⟩
    exact hf.2.2.1
  have hImage : TotallyBounded (F '' S) := by
    apply Approximation.tb_lipschitz hInput hB
    intro f hf g hg
    have hDiff := amplitude_sub hf.1 hg.1
    have hWeighted : Amplitude (weightAmp (labelWeight 2) (f - g)) := by
      rw [weightAmp_sub]
      exact amplitude_sub hf.2.1 hg.2.1
    have hEq : weightAmp (labelWeight 2) (f - g) =ᵐ[volume] weightAmp p (f - g) := by
      filter_upwards [hf.2.2.2, hg.2.2.2] with k hfk hgk
      by_cases hk : k ∈ J
      · simp only [weightAmp, p, indicator_of_mem hk]
      · simp [weightAmp, p, hk, hfk hk, hgk hk]
    have hCut := faceGreen_weight_bounded hp hB.le hBound hDiff
    change dist (F f) (F g) ≤ B * dist (ampLp f) (ampLp g)
    simp only [F, dist_eq_norm]
    rw [← ampLp_sub hf.2.1 hg.2.1, ← weightAmp_sub, ← ampLp_sub hf.1 hg.1,
      ampLp_congr hWeighted hCut.1 hEq, ampLp_norm hCut.1, ampLp_norm hDiff]
    exact hCut.2
  refine hImage.subset ?_
  rintro _ ⟨f, hf, hw, hfC, hs, hEq⟩
  exact ⟨f, show f ∈ S from ⟨hf, hw, hfC, hs⟩, hEq⟩

/-- The inverse multiplier is contractive on valid weighted amplitudes,
so their unweighted representatives form a totally bounded set. -/
theorem broad_compact_unweight {C : Set RealFrameAmbient} (hC : TotallyBounded C) :
    TotallyBounded {u : RealFrameAmbient | ∃ f : Amp, Amplitude f ∧
      Amplitude (weightAmp (labelWeight 2) f) ∧ ampLp (weightAmp (labelWeight 2) f) ∈ C ∧ ampLp f = u} := by
  let S : Set Amp := {f | Amplitude f ∧ Amplitude (weightAmp (labelWeight 2) f) ∧
    ampLp (weightAmp (labelWeight 2) f) ∈ C}
  let F (f : Amp) := ampLp (weightAmp (labelWeight 2) f)
  have hF : TotallyBounded (F '' S) := hC.subset <| by
    rintro _ ⟨f, hf, rfl⟩
    exact hf.2.2
  have hImage : TotallyBounded (ampLp '' S) := by
    apply Approximation.tb_lipschitz hF zero_lt_one
    intro f hf g hg
    simpa only [one_mul] using labelWeight_unweight_dist 2 hf.1 hg.1 hf.2.1 hg.2.1
  refine hImage.subset ?_
  rintro _ ⟨f, hf, hw, hfC, hEq⟩
  exact ⟨f, show f ∈ S from ⟨hf, hw, hfC⟩, hEq⟩

end QG.Scalar.Dynamics.Radiation
