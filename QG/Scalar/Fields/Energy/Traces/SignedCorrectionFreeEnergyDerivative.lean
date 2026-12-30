import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Deterministic native-energy derivatives of the convergent free Wick trace. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

private theorem nativeColumn_real_inner (x y : RealFrameAmbient) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  rw [RCLike.re_eq_complex_re] at hc
  linarith only [hr, hc]

private def squareTraceDerivative {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : E →L[ℝ] H) (x : E) : E →L[ℝ] ℝ :=
  ((1/2 : ℝ) • (innerSL ℝ (T x))).comp T

private theorem squareTraceDerivative_apply {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : E →L[ℝ] H) (x u : E) :
    squareTraceDerivative T x u = (1/2 : ℝ) * ⟪T x, T u⟫_ℝ := by
  simp only [squareTraceDerivative, comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]

private theorem squareTrace_hasFDerivAt {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : E →L[ℝ] H) (x : E) :
    HasFDerivAt (fun y => (1/4 : ℝ) * ‖T y‖^2) (squareTraceDerivative T x) x := by
  convert (T.hasFDerivAt (x := x)).norm_sq.const_mul (1/4 : ℝ) using 1
  ext u
  rw [squareTraceDerivative_apply]
  simp only [smul_apply, smul_eq_mul, two_nsmul, add_apply, comp_apply, innerSL_apply_apply]
  ring

private theorem squareTraceDerivative_norm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : E →L[ℝ] H) (x : E) :
    ‖squareTraceDerivative T x‖ ≤ ‖T‖^2 * ‖x‖ / 2 := by
  refine opNorm_le_bound _ (by positivity) fun u => ?_
  rw [squareTraceDerivative_apply, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  calc
    _ ≤ (1/2 : ℝ) * (‖T x‖ * ‖T u‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    _ ≤ (1/2 : ℝ) * ((‖T‖ * ‖x‖) * (‖T‖ * ‖u‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (T.le_opNorm x) (T.le_opNorm u) (norm_nonneg _) (by positivity))
        (by norm_num)
    _ = _ := by ring

/-- The physical free Wick trace has a Fréchet derivative in the native energy
norm. On original amplitude classes the derivative is the convergent mixed
column pairing with coefficient one half. -/
theorem signedFreeNativeTrace_energyDerivative (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (strength t : ℝ)
      {w : Space3 → ℝ} (_hw : Measurable w) (_hW : ∀ k, |w k| ≤ b),
      let E := (signedFreeNativeEnergyRead b).rangeRestrict
      let col (x : SignedFreeNativeBand b) :=
        signedFreeNativeColumn A B (zero_lt_one.trans_le hL) strength t w (frameRep x)
      ∃ (F : SignedFreeNativeEnergy b → ℝ)
        (D : SignedFreeNativeEnergy b → SignedFreeNativeEnergy b →L[ℝ] ℝ),
        (∀ q, HasFDerivAt F (D q) q ∧
          ‖D q‖ ≤ 2 * signedFreeNativeTracePrice C b L strength t * ‖q‖) ∧
        (∀ x, F (E x) = ∑' i, (1/4 : ℝ) * normAmp (col x i)^2) ∧
        ∀ x u, Summable (fun i => (pairAmp (col x i) (col u i)).re) ∧
          D (E x) (E u) = (1/2 : ℝ) * ∑' i, (pairAmp (col x i) (col u i)).re := by
  obtain ⟨C, hC, hMap⟩ := signedFreeNativeColumnMap_exists c
  refine ⟨C, hC, fun A B b L hb hL strength t w hw hW => ?_⟩
  let hL₀ : 0 < L := zero_lt_one.trans_le hL
  let E := (signedFreeNativeEnergyRead b).rangeRestrict
  let col (x : SignedFreeNativeBand b) :=
    signedFreeNativeColumn A B hL₀ strength t w (frameRep x)
  obtain ⟨T, hT, hCol⟩ := hMap A B hb hL strength t hw hW
  have hValid (x : SignedFreeNativeBand b) (i : ℕ) : Amplitude (col x i) :=
    signedFreeNativeColumn_valid A B hL₀ strength t hw (zero_le_one.trans hb) hW (frameRep x) i
  refine ⟨fun q => (1/4 : ℝ) * ‖T q‖^2, squareTraceDerivative T, ?_, ?_, ?_⟩
  · intro q
    refine ⟨squareTrace_hasFDerivAt T q, (squareTraceDerivative_norm T q).trans ?_⟩
    have h := mul_le_mul_of_nonneg_right hT (norm_nonneg q)
    linarith only [h]
  · intro x
    have hNorm : ‖T (E x)‖^2 = ∑' i, ‖T (E x) i‖^2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (T (E x))
    change (1/4 : ℝ) * ‖T (E x)‖^2 = ∑' i, (1/4 : ℝ) * normAmp (col x i)^2
    rw [hNorm, ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [hCol x i, ampLp_norm (hValid x i)]
  · intro x u
    have hPair (i : ℕ) : ⟪T (E x) i, T (E u) i⟫_ℝ =
        (pairAmp (col x i) (col u i)).re := by
      rw [hCol x i, hCol u i, nativeColumn_real_inner, ampLp_inner (hValid x i) (hValid u i)]
    refine ⟨(lp.summable_inner (𝕜 := ℝ) (T (E x)) (T (E u))).congr hPair, ?_⟩
    rw [squareTraceDerivative_apply, lp.inner_eq_tsum]
    exact congrArg ((1/2 : ℝ) * ·) (tsum_congr hPair)

/-- The exact directional derivative along any affine path of native band
amplitudes and its uniform price in the native energy norms. -/
theorem signedFreeNativeTrace_affineDerivative (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (A : Shear c) (B : WhiteBasis)
      {b L : ℝ} (_hb : 1 ≤ b) (hL : 1 ≤ L) (strength t : ℝ)
      {w : Space3 → ℝ} (_hw : Measurable w) (_hW : ∀ k, |w k| ≤ b)
      (x u : SignedFreeNativeBand b),
      let col (q : SignedFreeNativeBand b) :=
        signedFreeNativeColumn A B (zero_lt_one.trans_le hL) strength t w (frameRep q)
      let d := (1/2 : ℝ) * ∑' i, (pairAmp (col x i) (col u i)).re
      HasDerivAt (fun r : ℝ => ∑' i, (1/4 : ℝ) * normAmp (col (x + r • u) i)^2) d 0 ∧
      |d| ≤ 2 * signedFreeNativeTracePrice C b L strength t *
        normAmp (weightAmp (fun k => Real.sqrt ‖k‖) (frameRep x)) *
        normAmp (weightAmp (fun k => Real.sqrt ‖k‖) (frameRep u)) := by
  obtain ⟨C, hC, hD⟩ := signedFreeNativeTrace_energyDerivative c
  refine ⟨C, hC, fun A B b L hb hL strength t w hw hW x u => ?_⟩
  obtain ⟨F, D, hF, hValue, hDirection⟩ := hD A B hb hL strength t hw hW
  let E := (signedFreeNativeEnergyRead b).rangeRestrict
  let q := E x
  let v := E u
  have hPath : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
  have hAt : HasFDerivAt F (D q) (q + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using (hF q).1
  have hAffine (r : ℝ) : q + r • v = E (x + r • u) := by
    rw [map_add, map_smul]
  refine ⟨?_, ?_⟩
  · have h := hAt.comp_hasDerivAt 0 hPath
    rw [show (F ∘ fun r : ℝ => q + r • v) =
      (fun r : ℝ => ∑' i, (1/4 : ℝ) * normAmp
        (signedFreeNativeColumn A B (zero_lt_one.trans_le hL) strength t w
          (frameRep (x + r • u)) i)^2) from funext fun r => (congrArg F (hAffine r)).trans (hValue _),
      show D q v = _ from (hDirection x u).2] at h
    exact h
  · have hbnd := ((D q).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hF q).2 (norm_nonneg v))
    rw [show D q v = _ from (hDirection x u).2, Real.norm_eq_abs] at hbnd
    exact hbnd.trans_eq (by
      change _ * ‖signedFreeNativeEnergyRead b x‖ * ‖signedFreeNativeEnergyRead b u‖ = _
      rw [signedFreeNativeEnergyRead_norm, signedFreeNativeEnergyRead_norm])

end QG.Scalar.Fields
