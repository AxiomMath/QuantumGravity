import QG.Scalar.Dynamics.Einstein.Opening.OpeningBoundedArc

/-! Signed opening arcs at an arbitrary positive weighted radius. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- A forcing bound on the radius-`R` ball gives a signed arc in the
radius-`R/2` ball, with the derivative of the original field. -/
theorem orbit_arc_radius {R : ℝ} (hR : 0 < R) {B L : ℝ} (hB : 0 < B) (hL : 1 ≤ L)
    (F : ∀ {f : Amp}, Amplitude f → Amp)
    (hF : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      Amplitude (F hf) ∧ (∀ m, Amplitude (weightAmp (labelWeight m) (F hf))) ∧
      (∀ᵐ p ∂volume, B < ‖p‖ → F hf p = 0))
    (hSize : ∀ {f : Amp} (hf : Amplitude f),
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 2) f) ≤ R →
      ∃ u : Amp, Amplitude (weightAmp (labelWeight 2) u) ∧
        (∃ m : Space3 → ℝ, ∀ᵐ k ∂volume, F hf k = u k + Complex.I • ((m k : ℂ) • f k)) ∧
        normAmp (weightAmp (labelWeight 2) u) ≤ L * R / 4)
    (hLip : ∀ D > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
        normAmp (weightAmp (labelWeight 2) f) ≤ D →
        normAmp (weightAmp (labelWeight 2) g) ≤ D →
        normAmp (weightAmp (labelWeight 2) (F hf - F hg)) ≤
          K * normAmp (weightAmp (labelWeight 2) (f - g)))
    {x : Amp} (hx : Amplitude x) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) x))
    (hX : normAmp (weightAmp (labelWeight 2) x) ≤ R / 4) :
    ∃ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)), f 0 = x ∧
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, normAmp (weightAmp (labelWeight 2) (f t)) ≤ R / 2 ∧
        ∀ m, HasDerivAt (fun s => ampLp (weightAmp (labelWeight m) (L • f s)))
          (ampLp (weightAmp (labelWeight m) (F (hf t)))) t := by
  let W := weightAmp (labelWeight 2)
  let G : ∀ {f : Amp}, Amplitude f → Amp := fun hf => R⁻¹ • F (line_valid hf R)
  have hInv : 0 < R⁻¹ := inv_pos.mpr hR
  have hWeighted (a : ℝ) {f : Amp} {m : ℕ} (hf : Amplitude (weightAmp (labelWeight m) f)) :
      Amplitude (weightAmp (labelWeight m) (a • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hf a
  have hNorm (a : ℝ) {f : Amp} (hf : Amplitude (W f)) :
      normAmp (W (a • f)) = |a| * normAmp (W f) := by
    dsimp only [W]
    rw [weightAmp_real_smul, normAmp_real_smul _ hf]
  have hDiff {f g : Amp} (hf : Amplitude (W f)) (hg : Amplitude (W g)) :
      Amplitude (W (f - g)) := by
    dsimp only [W]
    rw [weightAmp_sub]
    exact amplitude_sub hf hg
  have hG {f : Amp} (hf : Amplitude f) (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
      Amplitude (G hf) ∧ (∀ m, Amplitude (weightAmp (labelWeight m) (G hf))) ∧
      (∀ᵐ p ∂volume, B < ‖p‖ → G hf p = 0) := by
    obtain ⟨hValid, hW, hSupp⟩ := hF (line_valid hf R) (fun m => hWeighted R (hfW m))
    refine ⟨line_valid hValid R⁻¹, fun m => hWeighted R⁻¹ (hW m), ?_⟩
    filter_upwards [hSupp] with p hp hOutside
    simp only [G, Pi.smul_apply, hp hOutside, smul_zero]
  have hGSize {f : Amp} (hf : Amplitude f)
      (hfW : ∀ m, Amplitude (weightAmp (labelWeight m) f)) (hfSize : normAmp (W f) ≤ 1) :
      ∃ u : Amp, Amplitude (W u) ∧
        (∃ m : Space3 → ℝ, ∀ᵐ k ∂volume, G hf k = u k + Complex.I • ((m k : ℂ) • f k)) ∧
        normAmp (W u) ≤ L / 4 := by
    have hSizeR : normAmp (W (R • f)) ≤ R := by
      rw [hNorm R (hfW 2), abs_of_pos hR]
      exact mul_le_of_le_one_right hR.le hfSize
    obtain ⟨u, hu, ⟨m, hm⟩, huSize⟩ :=
      hSize (line_valid hf R) (fun j => hWeighted R (hfW j)) hSizeR
    refine ⟨R⁻¹ • u, hWeighted R⁻¹ hu, ⟨m, ?_⟩, ?_⟩
    · filter_upwards [hm] with k hk
      change R⁻¹ • F (line_valid hf R) k = R⁻¹ • u k + Complex.I • ((m k : ℂ) • f k)
      rw [hk, smul_add, Pi.smul_apply, smul_comm R⁻¹ Complex.I, smul_comm R⁻¹ (m k : ℂ),
        ← mul_smul R⁻¹ R, inv_mul_cancel₀ hR.ne', one_smul]
    · rw [hNorm R⁻¹ hu, abs_of_pos hInv]
      calc
        _ ≤ R⁻¹ * (L * R / 4) := mul_le_mul_of_nonneg_left huSize hInv.le
        _ = (R⁻¹ * R) * (L / 4) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hR.ne', one_mul]
  have hGLip (D : ℝ) (hD : 0 < D) : ∃ K ≥ (0 : ℝ),
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
        normAmp (W f) ≤ D → normAmp (W g) ≤ D →
        normAmp (W (G hf - G hg)) ≤ K * normAmp (W (f - g)) := by
    obtain ⟨K, hK, hLipR⟩ := hLip (R * D) (mul_pos hR hD)
    refine ⟨K, hK, ?_⟩
    intro f g hf hg hfW hgW hfD hgD
    have hBound {q : Amp} (hq : Amplitude (W q)) (hqD : normAmp (W q) ≤ D) :
        normAmp (W (R • q)) ≤ R * D := by
      rw [hNorm R hq, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_left hqD hR.le
    have hfW' (m : ℕ) := hWeighted R (hfW m)
    have hgW' (m : ℕ) := hWeighted R (hgW m)
    have hPrice := hLipR (line_valid hf R) (line_valid hg R) hfW' hgW'
      (hBound (hfW 2) hfD) (hBound (hgW 2) hgD)
    rw [← smul_sub, hNorm R (hDiff (hfW 2) (hgW 2)), abs_of_pos hR] at hPrice
    have hOut := hDiff ((hF (line_valid hf R) hfW').2.1 2) ((hF (line_valid hg R) hgW').2.1 2)
    dsimp only [G]
    rw [← smul_sub, hNorm R⁻¹ hOut, abs_of_pos hInv]
    calc
      _ ≤ R⁻¹ * (K * (R * normAmp (W (f - g)))) := mul_le_mul_of_nonneg_left hPrice hInv.le
      _ = (R⁻¹ * R) * (K * normAmp (W (f - g))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hR.ne', one_mul]
  have hStartSize : normAmp (W (R⁻¹ • x)) ≤ 1 / 4 := by
    rw [hNorm R⁻¹ (hw 2), abs_of_pos hInv]
    calc
      _ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hX hInv.le
      _ = 1 / 4 := by rw [← mul_div_assoc, inv_mul_cancel₀ hR.ne']
  obtain ⟨f, hf, hStart, hfW, hPath⟩ := opening_bounded_arc hB hL G hG hGSize hGLip
    (line_valid hx R⁻¹) (fun m => hWeighted R⁻¹ (hw m)) hStartSize
  refine ⟨fun t => R • f t, fun t => line_valid (hf t) R, ?_,
    fun t m => hWeighted R (hfW t m), ?_⟩
  · change R • f 0 = x
    rw [hStart, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · intro t ht
    obtain ⟨hHalf, hDeriv⟩ := hPath t ht
    refine ⟨?_, fun m => ?_⟩
    · rw [hNorm R (hfW t 2), abs_of_pos hR]
      calc
        _ ≤ R * (1 / 2) := mul_le_mul_of_nonneg_left hHalf hR.le
        _ = R / 2 := by rw [← mul_div_assoc, mul_one]
    · have hInputLp (s : ℝ) : ampLp (weightAmp (labelWeight m) (L • (R • f s))) =
          R • ampLp (weightAmp (labelWeight m) (L • f s)) := by
        rw [smul_comm L R, weightAmp_real_smul _ R, ampLp_real_smul (hWeighted L (hfW s m))]
      have hOutputLp : R • ampLp (weightAmp (labelWeight m) (G (hf t))) =
          ampLp (weightAmp (labelWeight m) (F (line_valid (hf t) R))) := by
        dsimp only [G]
        rw [weightAmp_real_smul, ampLp_real_smul ((hF (line_valid (hf t) R)
            (fun j => hWeighted R (hfW t j))).2.1 m), smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      have h := (hDeriv m).const_smul R
      change HasDerivAt (fun s => R • ampLp (weightAmp (labelWeight m) (L • f s))) _ t at h
      simpa only [hInputLp, hOutputLp] using h

end QG.Scalar.Dynamics.Einstein
