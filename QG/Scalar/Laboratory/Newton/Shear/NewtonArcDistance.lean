import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Weighted displacement from an ordinary amplitude derivative on a signed arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open Geometry.Dirichlet (amplitude_norm_of_order x_sub)

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem arc_pair_xWeight (m : ℕ) (x y : Amp) :
    pairAmp (xWeight (2 * m) x) y = pairAmp (xWeight m x) (xWeight m y) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    two_mul, pow_add, Complex.ofReal_mul]
  ring

/-- A bound on the order-`m` velocity of the scaled path controls the
unscaled order-`m` displacement on either signed unit arc. -/
theorem newton_arc_distance (m : ℕ) {t L ε : ℝ} (ht : |t| ≤ 1) (hL : 0 < L) (hε : 0 ≤ ε)
    (f : ℝ → Amp) (hf : ∀ u ∈ uIcc 0 t, X (2 * m) (f u))
    (h : ∀ u ∈ uIcc 0 t, ∃ g : Amp, X m g ∧
      HasDerivAt (fun r => ampLp (L • f r)) (ampLp g) u ∧ xNorm m g ≤ L * ε) :
    ∀ u ∈ uIcc 0 t, xNorm m (f u - f 0) ≤ ε := by
  intro u hu
  let d := f u - f 0
  let w := xWeight (2 * m) d
  let N := xNorm m d
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hd : X (2 * m) d := x_sub (hf u hu) (hf 0 left_mem_uIcc)
  have hdm : X m d := (Geometry.lower_X (by omega : m ≤ 2 * m) hd).1
  have hw : Amplitude w := hd
  let P (r : ℝ) := (⟪ampLp w, ampLp (L • f r)⟫_ℂ).re
  have hDeriv (s : ℝ) (hs : s ∈ uIcc 0 t) :
      DifferentiableAt ℝ P s ∧ ‖deriv P s‖ ≤ (L * ε) * N := by
    obtain ⟨g, hg, hgDeriv, hgBound⟩ := h s hs
    have hgAmp := (amplitude_norm_of_order hg).1
    have hInner : HasDerivAt (fun r => ⟪ampLp w, ampLp (L • f r)⟫_ℂ) (pairAmp w g) s := by
      simpa only [inner_zero_left, add_zero, ampLp_inner hw hgAmp] using
        (hasDerivAt_const s (ampLp w)).inner ℂ hgDeriv
    have hP : HasDerivAt P (pairAmp w g).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hInner
    refine ⟨hP.differentiableAt, ?_⟩
    rw [hP.deriv, Real.norm_eq_abs]
    change |(pairAmp (xWeight (2 * m) d) g).re| ≤ _
    rw [arc_pair_xWeight]
    exact (Complex.abs_re_le_norm _).trans ((pair_bound hdm hg).trans
      ((mul_le_mul_of_nonneg_left hgBound hN).trans_eq (mul_comm _ _)))
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hDeriv s hs).1) (fun s hs => (hDeriv s hs).2) left_mem_uIcc hu
  have hSpan : ‖u - 0‖ ≤ |t| := by
    simpa [dist_comm (0 : ℝ), dist_eq_norm, Real.norm_eq_abs] using Real.dist_left_le_of_mem_uIcc hu
  have hRead (s : ℝ) (hs : s ∈ uIcc 0 t) : P s = L * (pairAmp w (f s)).re := by
    have ha := (amplitude_norm_of_order (hf s hs)).1
    change (⟪ampLp w, ampLp ((L : ℂ) • f s)⟫_ℂ).re = _
    rw [ampLp_inner hw (amplitude_smul _ ha), pair_smul_right, Complex.re_ofReal_mul]
  have hEndpoint : P u - P 0 = L * N^2 := by
    have huAmp := (amplitude_norm_of_order (hf u hu)).1
    have h0Amp := (amplitude_norm_of_order (hf 0 left_mem_uIcc)).1
    have hSubtract : pairAmp w (f u) - pairAmp w (f 0) = pairAmp w d := by
      rw [← ampLp_inner hw huAmp, ← ampLp_inner hw h0Amp, ← inner_sub_right,
        ← ampLp_sub huAmp h0Amp, ampLp_inner hw (amplitude_sub huAmp h0Amp)]
    rw [hRead u hu, hRead 0 left_mem_uIcc, ← mul_sub, ← Complex.sub_re, hSubtract]
    change L * (pairAmp (xWeight (2 * m) d) d).re = _
    rw [arc_pair_xWeight, pair_norm_sq hdm, ← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  have hBound : ‖P u - P 0‖ ≤ (L * ε) * N :=
    hMean.trans (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hL.le hε) hN) (hSpan.trans ht))
  rw [hEndpoint, Real.norm_of_nonneg (mul_nonneg hL.le (sq_nonneg _))] at hBound
  have hSq : N^2 ≤ ε * N :=
    (mul_le_mul_iff_right₀ hL).mp (by simpa only [mul_assoc] using hBound)
  change N ≤ ε
  rcases hN.eq_or_lt with hz | hp
  · exact hz ▸ hε
  · exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [pow_two] using hSq)

end QG.Scalar.Laboratory
