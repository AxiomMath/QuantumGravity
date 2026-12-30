import QG.Boson.LabelBounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! Growth of higher label norms from a derivative in the first label norm. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false

private theorem radial_weight_pair (m : ℕ) (hm : 1 ≤ m) (f g : Amp) :
    pairAmp (weightAmp (labelWeight (2 * m - 1)) f) (weightAmp (labelWeight 1) g) =
      pairAmp (weightAmp (labelWeight m) f) (weightAmp (labelWeight m) g) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  have hProduct : labelWeight (2 * m - 1) k * labelWeight 1 k =
      labelWeight m k * labelWeight m k := by
    have hOrder : 2 * m - 1 + 1 = m + m := by omega
    simp only [labelWeight]
    calc
      _ = (1 + ‖k‖) ^ (2 * m - 1 + 1) * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) ^ 2 := by
        rw [pow_add]
        ring
      _ = _ := by rw [hOrder, pow_add]; ring
  have hProductComplex : (labelWeight (2 * m - 1) k : ℂ) * (labelWeight 1 k : ℂ) =
      (labelWeight m k : ℂ) * (labelWeight m k : ℂ) := by
    exact_mod_cast hProduct
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  calc
    _ = ((labelWeight (2 * m - 1) k : ℂ) * (labelWeight 1 k : ℂ)) *
        (conj (f k i) * g k i) := by ring
    _ = _ := by rw [hProductComplex]; ring

/-- The real velocity pairing controls the higher label norm on either signed
unit arc. The path is differentiated only in the first label norm. -/
theorem newton_radial_weight (m : ℕ) (hm : 1 ≤ m) {L t : ℝ} (hL : 0 < L) (ht : |t| ≤ 1)
    (f : ℝ → Amp) (hw : ∀ u ∈ uIcc 0 t, ∀ j, Amplitude (weightAmp (labelWeight j) (f u)))
    (hc : ContinuousOn (fun u => normAmp (weightAmp (labelWeight m) (f u))) (uIcc 0 t))
    (h : ∀ u ∈ uIcc 0 t, ∃ g : Amp, Amplitude (weightAmp (labelWeight 1) g) ∧
      Amplitude (weightAmp (labelWeight m) g) ∧
        HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (L • f r)))
          (ampLp (weightAmp (labelWeight 1) g)) u ∧
        |(pairAmp (weightAmp (labelWeight m) (f u)) (weightAmp (labelWeight m) g)).re| ≤
          L * normAmp (weightAmp (labelWeight m) (f u))^2 / 4000) :
    ∀ u ∈ uIcc 0 t, normAmp (weightAmp (labelWeight m) (f u)) ≤
      2 * normAmp (weightAmp (labelWeight m) (f 0)) := by
  let N (s : ℝ) := normAmp (weightAmp (labelWeight m) (f s))
  let a (s : ℝ) := 1 - |s| / 2
  have hNonneg (s : ℝ) : 0 ≤ N s := Real.sqrt_nonneg _
  have hHalf (s : ℝ) (hs : s ∈ uIcc 0 t) : 1 / 2 ≤ a s := by
    have hSpan : |s| ≤ |t| := by
      simpa [dist_comm (0 : ℝ), dist_eq_norm, Real.norm_eq_abs] using Real.dist_left_le_of_mem_uIcc hs
    dsimp only [a]
    linarith
  have hA (s : ℝ) : a s ≤ 1 := by
    dsimp only [a]
    linarith [abs_nonneg s]
  have hA0 : a 0 = 1 := by simp [a]
  have hCont : ContinuousOn (fun s => a s * N s) (uIcc 0 t) :=
    (show Continuous a by dsimp only [a]; fun_prop).continuousOn.mul hc
  obtain ⟨q, hq, hMax⟩ := isCompact_uIcc.exists_isMaxOn ⟨0, left_mem_uIcc⟩ hCont
  have hPeak : a q * N q ≤ N 0 := by
    by_contra! hPeak
    have hqNe : q ≠ 0 := by
      rintro rfl
      rw [hA0, one_mul] at hPeak
      exact (lt_irrefl _) hPeak
    have hNq : 0 < N q := by
      by_contra! hNq
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hHalf q hq] : 0 ≤ a q) hNq
      linarith [hNonneg 0]
    let w := weightAmp (labelWeight (2 * m - 1)) (f q)
    have hwFixed : Amplitude w := hw q hq _
    let p (s : ℝ) := (⟪ampLp w, ampLp (weightAmp (labelWeight 1) (L • f s))⟫_ℂ).re
    have hRead (s : ℝ) (hs : s ∈ uIcc 0 t) :
        p s = L * (pairAmp (weightAmp (labelWeight m) (f q))
          (weightAmp (labelWeight m) (f s))).re := by
      have hScale : weightAmp (labelWeight 1) (L • f s) =
          (L : ℂ) • weightAmp (labelWeight 1) (f s) := by
        funext k i
        simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        ring
      dsimp only [p]
      rw [hScale, ampLp_inner hwFixed (amplitude_smul _ (hw s hs 1)), pair_smul_right,
        Complex.re_ofReal_mul, radial_weight_pair m hm]
    have hAt : p q = L * N q ^ 2 := by
      rw [hRead q hq, pair_norm_sq (hw q hq m), ← Complex.ofReal_pow, Complex.ofReal_re]
    have hTestMax : IsMaxOn (fun s => a s * p s) (uIcc 0 t) q := by
      intro s hs
      have hBound := (le_abs_self _).trans <|
        (Complex.abs_re_le_norm _).trans (pair_bound (hw q hq m) (hw s hs m))
      change a s * p s ≤ a q * p q
      rw [hRead s hs, hAt]
      calc
        _ ≤ a s * (L * (N q * N s)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hBound hL.le) (by linarith [hHalf s hs])
        _ = (L * N q) * (a s * N s) := by ring
        _ ≤ (L * N q) * (a q * N q) := mul_le_mul_of_nonneg_left (hMax hs)
          (mul_nonneg hL.le (hNonneg q))
        _ = _ := by ring
    obtain ⟨g, hgFirst, _, hgDeriv, hgPair⟩ := h q hq
    let d := (pairAmp (weightAmp (labelWeight m) (f q)) (weightAmp (labelWeight m) g)).re
    have hInner : HasDerivAt
        (fun s => ⟪ampLp w, ampLp (weightAmp (labelWeight 1) (L • f s))⟫_ℂ)
        (pairAmp w (weightAmp (labelWeight 1) g)) q := by
      simpa only [inner_zero_left, add_zero, ampLp_inner hwFixed hgFirst] using
        (hasDerivAt_const q (ampLp w)).inner ℂ hgDeriv
    have hp : HasDerivAt p d q := by
      have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hInner
      change HasDerivAt p (pairAmp (weightAmp (labelWeight (2 * m - 1)) (f q))
        (weightAmp (labelWeight 1) g)).re q at hp
      rwa [radial_weight_pair m hm] at hp
    let σ : ℝ := SignType.sign q
    have ha : HasDerivAt a (-(σ / 2)) q := ((hasDerivAt_abs hqNe).div_const 2).const_sub 1
    have hSign : σ * q = |q| := by
      rcases hqNe.lt_or_gt with hNeg | hPos
      · simp [σ, hNeg, abs_of_neg hNeg]
      · simp [σ, hPos, abs_of_pos hPos]
    have hInward : -q ∈ posTangentConeAt (uIcc 0 t) q := by
      simpa only [zero_sub] using sub_mem_posTangentConeAt_of_segment_subset
        ((convex_uIcc (𝕜 := ℝ) 0 t).segment_subset hq left_mem_uIcc)
    have hNonpos : (-q) * ((-(σ / 2)) * p q + a q * d) ≤ 0 := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using
        hTestMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
          (ha.mul hp).hasFDerivAt.hasFDerivWithinAt hInward
    have hAbs : |(-q) * (a q * d)| ≤ |q| * (L * N q ^ 2 / 4000) := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith [hHalf q hq] : 0 ≤ a q)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg d) (hA q)).trans hgPair) (abs_nonneg q)
    have hLoss : -(|q| * (L * N q ^ 2 / 4000)) ≤ (-q) * (a q * d) :=
      (neg_le_neg hAbs).trans (neg_abs_le _)
    have hEq : (-q) * ((-(σ / 2)) * p q + a q * d) =
        |q| * (L * N q ^ 2) / 2 + (-q) * (a q * d) := by
      rw [hAt, ← hSign]
      ring
    have hPositive : 0 < |q| * (L * N q ^ 2 / 2 - L * N q ^ 2 / 4000) := by
      have hNorm : 0 < L * N q ^ 2 := mul_pos hL (sq_pos_of_pos hNq)
      exact mul_pos (abs_pos.mpr hqNe) (by linarith)
    rw [hEq] at hNonpos
    linarith only [hNonpos, hLoss, hPositive]
  intro u hu
  have hBound := (hMax hu).trans hPeak
  have hLower := mul_le_mul_of_nonneg_right (hHalf u hu) (hNonneg u)
  change N u ≤ 2 * N 0
  linarith only [hLower, hBound]

end QG.Scalar.Laboratory
