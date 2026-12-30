import QG.Scalar.Geometry.Normalization.EpochProjection
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false

open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_gain {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (U V : amplitudeSpace →L[ℝ] amplitudeSpace)
    (hV : ∀ u v, (⟪U u,v⟫_ℂ).re = (⟪u,V v⟫_ℂ).re)
    (h : ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      amplitudePoint hg = V (amplitudePoint hf) →
      let w := fun k : Space3 => 1+b*‖k‖
      Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ M * normAmp f)
    {z : Amp} (hz : Amplitude z) :
    ‖U (amplitudePoint hz)‖ ≤ M * normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) := by

  let w (k : Space3) : ℝ := 1 + b * ‖k‖
  let r (k : Space3) : ℝ := (w k)⁻¹
  have hw (k : Space3) : 1 ≤ w k :=
    le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg _))
  have hzR : Amplitude (weightedAmp z r) := by
    apply weighted_amp_of_bound hz (by dsimp [r, w]; fun_prop) zero_le_one
    intro k
    change |(w k)⁻¹| ≤ 1
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hw k)))]
    exact inv_le_one_of_one_le₀ (hw k)
  let y := U (amplitudePoint hz)
  obtain ⟨f, hf, hfPoint⟩ := point_repr y
  obtain ⟨g, hg, hgPoint⟩ := point_repr (V y)
  obtain ⟨hgW, hgNorm⟩ := h hf hg (hgPoint.trans (congrArg V hfPoint.symm))
  have hfNorm : normAmp f = ‖y‖ := by
    rw [← hfPoint]
    exact (ampLp_norm hf).symm
  have hCancel : weightedAmp (weightedAmp g w) r = g := by
    funext k
    change (w k)⁻¹ • (w k • g k) = g k
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hw k)).ne', one_smul]
  have hPair : pairAmp z g = pairAmp (weightedAmp z r) (weightedAmp g w) := by
    rw [weighted_amp_pair, hCancel]
  have hAdj : ‖y‖ ^ 2 = (pairAmp (weightedAmp z r) (weightedAmp g w)).re := by
    calc
      ‖y‖ ^ 2 = (⟪y,y⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) y
      _ = (⟪amplitudePoint hz,V y⟫_ℂ).re := hV (amplitudePoint hz) y
      _ = _ := by rw [← hgPoint, amplitudePoint_inner hz hg, hPair]
  change ‖y‖ ≤ M * normAmp (weightedAmp z r)
  rcases eq_or_lt_of_le (norm_nonneg y) with hy | hy
  · rw [← hy]
    exact mul_nonneg hM (Real.sqrt_nonneg _)
  · apply le_of_mul_le_mul_right _ hy
    rw [← pow_two, hAdj]
    calc
      _ ≤ normAmp (weightedAmp z r) * normAmp (weightedAmp g w) :=
        (Complex.re_le_norm _).trans (pair_bound hzR hgW)
      _ ≤ normAmp (weightedAmp z r) * (M * normAmp f) :=
        mul_le_mul_of_nonneg_left hgNorm (Real.sqrt_nonneg _)
      _ = _ := by rw [hfNorm]; ring

end QG.Scalar.Fields
