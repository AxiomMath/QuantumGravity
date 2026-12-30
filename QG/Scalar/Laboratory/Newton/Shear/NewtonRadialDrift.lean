import QG.Boson.AmpSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Relative drift of the squared amplitude norm on a signed unit arc. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A small real velocity pairing controls the squared norm throughout
the interval between zero and either signed time with magnitude at most one. -/
theorem newton_radial_drift {t L : ℝ} (ht : |t| ≤ 1) (hL : 0 < L) (f : ℝ → Amp)
    (hf : ∀ u ∈ uIcc 0 t, Amplitude (f u))
    (h : ∀ u ∈ uIcc 0 t, ∃ g : Amp, Amplitude g ∧
      HasDerivAt (fun r => ampLp (L • f r)) (ampLp g) u ∧
      |(pairAmp (f u) g).re| ≤ L * normAmp (f u)^2 / 4000) :
    ∀ u ∈ uIcc 0 t, |L * normAmp (f u)^2 - L * normAmp (f 0)^2| ≤ L * normAmp (f 0)^2 / 1000 ∧
      normAmp (f u) ≤ 2 * normAmp (f 0) := by
  classical
  let : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal
  let p (s : ℝ) := ampLp (L • f s)
  let g (s : ℝ) : Amp := if hs : s ∈ uIcc 0 t then Classical.choose (h s hs) else 0
  have hg (s : ℝ) (hs : s ∈ uIcc 0 t) : Amplitude (g s) ∧
      HasDerivAt p (ampLp (g s)) s ∧ |(pairAmp (f s) (g s)).re| ≤ L * normAmp (f s)^2 / 4000 := by
    simpa only [g, dite_eq_left hs] using Classical.choose_spec (h s hs)
  let E (s : ℝ) := ‖p s‖ ^ 2
  let rate (s : ℝ) := 2 * (⟪p s, ampLp (g s)⟫_ℂ).re
  have hp (s : ℝ) (hs : s ∈ uIcc 0 t) : p s = (L : ℂ) • ampLp (f s) := by
    change ampLp ((L : ℂ) • f s) = _
    exact ampLp_smul (L : ℂ) (hf s hs)
  have hEnergy (s : ℝ) (hs : s ∈ uIcc 0 t) : E s = L^2 * normAmp (f s)^2 := by
    dsimp only [E]
    rw [hp s hs, norm_smul, Complex.norm_real, Real.norm_of_nonneg hL.le,
      ampLp_norm (hf s hs), mul_pow]
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt E (rate s) (uIcc 0 t) s := (hg s hs).2.1.hasDerivWithinAt.norm_sq
  have hRate (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖rate s‖ ≤ E s / 2000 := by
    have hL₂ : 0 ≤ 2 * L := by positivity
    dsimp only [rate]
    rw [hp s hs, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      ampLp_inner (hf s hs) (hg s hs).1, Real.norm_eq_abs, ← mul_assoc,
      abs_mul, abs_of_nonneg hL₂, hEnergy s hs]
    exact (mul_le_mul_of_nonneg_left (hg s hs).2.2 hL₂).trans_eq (by ring)
  have hContinuous : ContinuousOn E (uIcc 0 t) :=
    fun s hs => (hDeriv s hs).continuousWithinAt
  obtain ⟨q, hq, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ hContinuous
  have hMean (s : ℝ) (hs : s ∈ uIcc 0 t) : |E s - E 0| ≤ E q / 2000 := by
    have hBound (r : ℝ) (hr : r ∈ uIcc 0 t) : ‖rate r‖ ≤ E q / 2000 :=
      (hRate r hr).trans (div_le_div_of_nonneg_right (hMax hr) (by norm_num))
    have hMove := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hDeriv hBound left_mem_uIcc hs
    have hSpan : ‖s - 0‖ ≤ |t| := by
      simpa [dist_comm (0 : ℝ), dist_eq_norm, Real.norm_eq_abs] using Real.dist_left_le_of_mem_uIcc hs
    rw [Real.norm_eq_abs] at hMove
    exact hMove.trans (mul_le_of_le_one_right (by positivity : 0 ≤ E q / 2000) (hSpan.trans ht))
  have hPeak : E q ≤ 2 * E 0 := by
    have hDiff := (le_abs_self (E q - E 0)).trans (hMean q hq)
    linarith only [hDiff, sq_nonneg (‖p q‖)]
  intro u hu
  have hOsc : |E u - E 0| ≤ E 0 / 1000 := by linarith only [hMean u hu, hPeak]
  have hSq := (hMax hu).trans hPeak
  have hLsq := sq_pos_of_pos hL
  rw [hEnergy u hu, hEnergy 0 left_mem_uIcc, ← mul_sub, abs_mul,
    abs_of_pos hLsq, mul_div_assoc] at hOsc
  rw [hEnergy u hu, hEnergy 0 left_mem_uIcc, mul_left_comm (2 : ℝ) (L^2)] at hSq
  constructor
  · rw [← mul_sub, abs_mul, abs_of_pos hL, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hLsq).mp hOsc) hL.le
  · have hNonneg : 0 ≤ 2 * normAmp (f 0) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ hNonneg
    calc
      _ ≤ 2 * normAmp (f 0)^2 := (mul_le_mul_iff_right₀ hLsq).mp hSq
      _ ≤ (2 * normAmp (f 0))^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end QG.Scalar.Laboratory
