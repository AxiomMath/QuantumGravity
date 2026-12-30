import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! Conservation of the amplitude norm in a fixed measurable band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private openingIndicator openingIndicator_ampLp
  from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A vanishing restricted pairing makes the norm in that band constant
along the signed segment. -/
theorem broad_restricted_norm {F D : ℝ → Amp} {t : ℝ} {V : Set Space3}
    (hV : MeasurableSet V) (hf : ∀ s, Amplitude (F s))
    (hd : ∀ s ∈ uIcc (0:ℝ) t, Amplitude (D s) ∧
      HasDerivAt (fun r => ampLp (F r)) (ampLp (D s)) s)
    (hp : ∀ s ∈ uIcc (0:ℝ) t, (pairAmp (D s) (V.indicator (F s))).re = 0) :
    normAmp (V.indicator (F t)) = normAmp (V.indicator (F 0)) := by
  let : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal
  let p (s : ℝ) := ampLp (V.indicator (F s))
  have hfV (s : ℝ) := annulus_indicator_valid hV (hf s)
  have hZero (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) :
      HasDerivWithinAt (fun r => ‖p r‖ ^ 2) 0 (uIcc 0 t) s := by
    obtain ⟨hD, hDeriv⟩ := hd s hs
    have hCut : HasDerivAt p (ampLp (V.indicator (D s))) s := by
      have h := ((openingIndicator hV).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hDeriv
      change HasDerivAt (fun r => openingIndicator hV (ampLp (F r)))
        (openingIndicator hV (ampLp (D s))) s at h
      simpa only [p, openingIndicator_ampLp hV hD, fun r => openingIndicator_ampLp hV (hf r)] using h
    have hPair : pairAmp (V.indicator (F s)) (V.indicator (D s)) =
        pairAmp (V.indicator (F s)) (D s) := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by by_cases hk : k ∈ V <;> simp [hk]
    have hSlope : (pairAmp (V.indicator (F s)) (V.indicator (D s))).re = 0 := by
      rw [hPair, ← pair_conj (D s) (V.indicator (F s)), Complex.conj_re, hp s hs]
    have hSq : HasDerivAt (fun r => ‖p r‖ ^ 2)
        (2 * (⟪p s, ampLp (V.indicator (D s))⟫_ℂ).re) s := hCut.norm_sq
    have hSqZero : HasDerivAt (fun r => ‖p r‖ ^ 2) 0 s := by
      simpa only [p, ampLp_inner (hfV s) (annulus_indicator_valid hV hD), hSlope, mul_zero] using hSq
    exact hSqZero.hasDerivWithinAt
  have hBound := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (f' := fun _ => 0) hZero (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
  have hSq : ‖p t‖ ^ 2 = ‖p 0‖ ^ 2 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hBound
  rw [← ampLp_norm (hfV t), ← ampLp_norm (hfV 0)]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp hSq

end QG.Scalar.Dynamics.Radiation
