import QG.Scalar.Fields.Returns.Closing.RareReturnSecondDerivative
import QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
import Mathlib.Analysis.Calculus.MeanValue

/-! Signed finite-strength bounds for the installed Stone lines. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Set

private theorem stone_zero {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) (v : H.E) : U 0 v = v := by
  rw [hU.1]
  change G.bounded (Recognition.wave 0) v = v
  rw [waveZero, boundedOne]

/-- An exact Stone line is Lipschitz on an input in the first domain,
with speed equal to the norm of its generator output. -/
theorem rareReturn_stone_move {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {v y : H.E} (hy : Graph G.operator v y) (a b : ℝ) :
    ‖U b v - U a v‖ ≤ |b - a| * ‖y‖ := by
  have h (s : ℝ) := (stoneAlong hU hy s).2
  have hNorm (s : ℝ) : ‖Complex.I • U s y‖ = ‖y‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, (U s).norm_map]
  have hMean := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (h s).differentiableAt) (C := ‖y‖)
    (fun s _ => by rw [(h s).deriv, hNorm]) (mem_univ a) (mem_univ b)
  simpa only [Real.norm_eq_abs, mul_comm ‖y‖] using hMean

/-- A second generator graph membership gives the exact Hilbert-norm
Taylor remainder for an installed Stone line, at either sign of strength. -/
theorem rareReturn_stone_taylor {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone G U) {v y z : H.E} (hy : Graph G.operator v y)
    (hz : Graph G.operator y z) (b : ℝ) :
    ‖U b v - v - ((b : ℂ) * Complex.I) • y‖ ≤ b ^ 2 / 2 * ‖z‖ := by
  let df (t : ℝ) := Complex.I • U t y
  let ddf (t : ℝ) := Complex.I • (Complex.I • U t z)
  have hDeriv (t : ℝ) : HasDerivAt (fun s => U s v) (df t) t := (stoneAlong hU hy t).2
  have hDeriv₂ (t : ℝ) : HasDerivAt df (ddf t) t := (stoneAlong hU hz t).2.const_smul Complex.I
  have hC : Continuous ddf := by
    have hBound : Continuous fun t => U t z := by
      simp_rw [hU.1]
      change Continuous fun t => G.bounded (Recognition.wave t) z
      exact continuousBoundedOrbit G z
        (by unfold Function.uncurry Recognition.wave; fun_prop)
        zero_le_one fun t e => by rw [waveNorm]
    exact (hBound.const_smul Complex.I).const_smul Complex.I
  have hNorm (t : ℝ) : ‖ddf t‖ = ‖z‖ := by
    simp only [ddf, norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map]
  obtain ⟨y', hy', hbound⟩ := rareReturn_graph_taylor_signed (b := b) (M := ‖z‖)
    (multClosed G (f := 1) bbOne.1)
    (fun t _ => (hDeriv t).hasDerivWithinAt) (fun t _ => (hDeriv₂ t).hasDerivWithinAt)
    hC.continuousOn hC.continuousOn (fun t _ => ⟨graphOne G _, (hNorm t).le⟩)
  rw [graphUnique hy' (graphOne G _)] at hbound
  simp only [stone_zero hU, df, smul_smul, ← sub_sub] at hbound
  convert hbound using 1
  ring

/-- The exact two-line product requires only the two second vacuum columns
and the second generator applied to the waited first column. The outer
unitaries carry the first remainder without a loss. -/
theorem rareReturn_twoStone_taylor {H : Hilbert} {G₁ G₂ : Spectrum H}
    {U₁ U₂ : ℝ → Unitary H H} (h₁ : Stone G₁ U₁) (h₂ : Stone G₂ U₂)
    (W : Unitary H H) {v y₁ y₂ z₁ z₂ z₁₂ : H.E} (hv : W v = v)
    (hy₁ : Graph G₁.operator v y₁) (hy₂ : Graph G₂.operator v y₂)
    (hz₁ : Graph G₁.operator y₁ z₁) (hz₂ : Graph G₂.operator y₂ z₂)
    (hz₁₂ : Graph G₂.operator (W y₁) z₁₂) (b : ℝ) :
    ‖U₂ b (W (U₁ b v)) - v - ((b : ℂ) * Complex.I) • (W y₁ + y₂)‖ ≤
      b ^ 2 / 2 * (‖z₁‖ + ‖z₂‖ + 2 * ‖z₁₂‖) := by
  let q := (b : ℂ) * Complex.I
  let e₁ := U₁ b v - v - q • y₁
  let e₂ := U₂ b v - v - q • y₂
  have he : U₂ b (W (U₁ b v)) - v - q • (W y₁ + y₂) =
      U₂ b (W e₁) + e₂ + q • (U₂ b (W y₁) - W y₁) := by
    dsimp only [e₁, e₂]
    simp only [map_sub, map_smul, hv, smul_add, smul_sub]
    abel
  have hcross := rareReturn_stone_move h₂ hz₁₂ 0 b
  rw [stone_zero h₂, sub_zero] at hcross
  have hq : ‖q‖ = |b| := by simp [q, Real.norm_eq_abs]
  rw [he]
  calc
    _ ≤ ‖e₁‖ + ‖e₂‖ + |b| * ‖U₂ b (W y₁) - W y₁‖ := by
      simpa only [LinearIsometryEquiv.norm_map, norm_smul, hq] using
        (norm_add_le (U₂ b (W e₁) + e₂) (q • (U₂ b (W y₁) - W y₁))).trans
          (add_le_add (norm_add_le (U₂ b (W e₁)) e₂) le_rfl)
    _ ≤ b ^ 2 / 2 * ‖z₁‖ + b ^ 2 / 2 * ‖z₂‖ + |b| * (|b| * ‖z₁₂‖) :=
      add_le_add (add_le_add (rareReturn_stone_taylor h₁ hy₁ hz₁ b)
        (rareReturn_stone_taylor h₂ hy₂ hz₂ b)) (mul_le_mul_of_nonneg_left hcross (abs_nonneg b))
    _ = _ := by rw [← sq_abs b]; ring

/-- At fixed positive dilation the actual exit has a signed quadratic
remainder in Hilbert norm. The cross column uses the installed wait,
while both second vacuum columns use the physical field generators. -/
theorem rareReturn_twoKick_stone_taylor {c : Constants} {x : Realized c}
    (w : Field x) (z : Label) (hz : Annular (amplitude c.hbar z)) (T : ℝ) {L : ℝ} (hL : 0 < L) :
    let g₁ := L • dilate L (amplitude c.hbar z)
    let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let W := x.wait (L * T)
    ∀ {y₁ y₂ z₁ z₂ z₁₂ : x.H.E},
      Graph (w.Φ g₁).operator x.o y₁ → Graph (w.Φ g₂).operator x.o y₂ →
      Graph (w.Φ g₁).operator y₁ z₁ → Graph (w.Φ g₂).operator y₂ z₂ →
      Graph (w.Φ g₂).operator (W y₁) z₁₂ → ∀ b : ℝ,
        ‖exitRun w (closingPulse c T z hz) L b x.o - x.o -
          ((b : ℂ) * Complex.I) • (W y₁ + y₂)‖ ≤
          b ^ 2 / 2 * (‖z₁‖ + ‖z₂‖ + 2 * ‖z₁₂‖) := by
  dsimp only
  let g₁ := L • dilate L (amplitude c.hbar z)
  let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
  let W := x.wait (L * T)
  have hg₁ : Amplitude g₁ := line_valid (dilate_valid hL hz.1) L
  have hg₂ : Amplitude g₂ := line_valid (dilate_valid hL (amplitude_neg (freeFlight_valid T hz.1))) L
  intro y₁ y₂ z₁ z₂ z₁₂ hy₁ hy₂ hz₁ hz₂ hz₁₂ b
  have hExit : exitRun w (closingPulse c T z hz) L b x.o =
      w.W (b • g₂) (W (w.W (b • g₁) x.o)) := by
    rw [closingPulse_exit_apply]
    simp only [g₁, g₂, W, smul_smul, mul_comm L b]
  rw [hExit]
  exact rareReturn_twoStone_taylor (w.physical g₁ hg₁) (w.physical g₂ hg₂) W
    (x.D.S.stationary _) hy₁ hy₂ hz₁ hz₂ hz₁₂ b

end QG.Scalar.Fields
