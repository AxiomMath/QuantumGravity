import QG.Scalar.BlackHoles.Records.Release.OldRegisterDistanceFilter
import QG.Scalar.BlackHoles.Records.Release.OldRegisterSector
import QG.Boson.FreeFlight
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Physical one-particle free flight in operator norm on bounded momentum bands. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
open QG.ScalarModel QG.Boson QG.Scalar.Geometry

namespace QG.Scalar.Records.OldRegister

local notation "Symbol" => BoundedContinuousFunction Space3 ℂ

local instance movingFreeAdd (V : Submodule ℂ amplitudeSpace) : NormedAddCommGroup V :=
  V.normedAddCommGroup
local instance movingFreeSpace (V : Submodule ℂ amplitudeSpace) : NormedSpace ℂ V := V.normedSpace
local instance movingFreeMapAdd (V : Submodule ℂ amplitudeSpace) :
    NormedAddCommGroup (V →L[ℂ] amplitudeSpace) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance movingFreeMapSpace (V : Submodule ℂ amplitudeSpace) :
    NormedSpace ℝ (V →L[ℂ] amplitudeSpace) :=
  ContinuousLinearMap.toNormedSpace

private theorem movingSymbol_memLp (f : Symbol) : MemLp f ∞ volume :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

private theorem movingSymbol_raw_rep (f : Symbol) (u : RealFrameAmbient) :
    frameRep (legMultiply (movingSymbol_memLp f) u) =ᵐ[volume]
      fun k => f k • frameRep u k := by
  filter_upwards [legMultiply_ae (movingSymbol_memLp f) u] with k hk
  exact congrArg WithLp.ofLp hk

private def movingSymbolMultiply (V : Submodule ℂ amplitudeSpace) (f : Symbol) :
    V →L[ℂ] amplitudeSpace :=
  ((legMultiply (movingSymbol_memLp f)).comp
    (amplitudeSpace.subtypeL.comp V.subtypeL)).codRestrict amplitudeSpace fun u => by
      change ∀ᵐ k ∂volume, Screen k
        (frameRep (legMultiply (movingSymbol_memLp f) (u.val : RealFrameAmbient)) k)
      filter_upwards [movingSymbol_raw_rep f (u.val : RealFrameAmbient), u.val.property]
        with k hk hu
      rw [hk]
      exact screen_smul (f k) hu

private theorem movingSymbolMultiply_rep (V : Submodule ℂ amplitudeSpace) (f : Symbol) (u : V) :
    rep (movingSymbolMultiply V f u) =ᵐ[volume] fun k => f k • rep u.val k :=
  movingSymbol_raw_rep f u.val

private theorem movingSymbolMultiply_norm (V : Submodule ℂ amplitudeSpace) (f : Symbol) :
    ‖movingSymbolMultiply V f‖ ≤ ‖f‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  change ‖legMultiply (movingSymbol_memLp f) (u.val : RealFrameAmbient)‖ ≤
    ‖f‖ * ‖(u.val : RealFrameAmbient)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [legMultiply_ae (movingSymbol_memLp f) (u.val : RealFrameAmbient)] with k hk
  rw [hk, norm_smul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm k) (norm_nonneg _)

private theorem movingSymbolMultiply_add (V : Submodule ℂ amplitudeSpace) (f g : Symbol) :
    movingSymbolMultiply V (f + g) = movingSymbolMultiply V f + movingSymbolMultiply V g := by
  ext1 u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [movingSymbolMultiply_rep V (f + g) u, movingSymbolMultiply_rep V f u,
    movingSymbolMultiply_rep V g u, frameRep_add (movingSymbolMultiply V f u)
      (movingSymbolMultiply V g u)] with k hfg hf hg hadd
  change rep (movingSymbolMultiply V (f + g) u) k =
    frameRep ((movingSymbolMultiply V f u : RealFrameAmbient) +
      (movingSymbolMultiply V g u : RealFrameAmbient)) k
  exact hfg.trans ((add_smul (f k) (g k) (rep u.val k)).trans
    ((congrArg₂ (fun a b : Fibre => a + b) hf.symm hg.symm).trans hadd.symm))

private theorem movingSymbolMultiply_smul (V : Submodule ℂ amplitudeSpace) (r : ℝ) (f : Symbol) :
    movingSymbolMultiply V (r • f) = r • movingSymbolMultiply V f := by
  ext1 u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [movingSymbolMultiply_rep V (r • f) u, movingSymbolMultiply_rep V f u,
    frameRep_smul (r : ℂ) (movingSymbolMultiply V f u)] with k hrf hf hr
  change rep (movingSymbolMultiply V (r • f) u) k =
    frameRep ((r : ℂ) • (movingSymbolMultiply V f u : RealFrameAmbient)) k
  rw [hrf, hr, Pi.smul_apply]
  change _ = (r : ℂ) • rep (movingSymbolMultiply V f u) k
  rw [hf, BoundedContinuousFunction.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r, smul_smul, smul_eq_mul]
  rfl

private def movingSymbolMultiplyL (V : Submodule ℂ amplitudeSpace) :
    Symbol →L[ℝ] (V →L[ℂ] amplitudeSpace) := by
  let L : Symbol →ₗ[ℝ] (V →L[ℂ] amplitudeSpace) :=
    { toFun := movingSymbolMultiply V
      map_add' := movingSymbolMultiply_add V
      map_smul' := movingSymbolMultiply_smul V }
  refine L.mkContinuous 1 fun f => ?_
  change ‖movingSymbolMultiply V f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact movingSymbolMultiply_norm V f

private def movingFlightSymbol (t : ℝ) : Symbol :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun k => Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))) (by fun_prop) 1
    (fun _ => by simp [Complex.norm_exp, Complex.mul_re])

private theorem movingFlightSymbol_norm (t : ℝ) (k : Space3) : ‖movingFlightSymbol t k‖ = 1 := by
  change ‖Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))‖ = 1
  simp [Complex.norm_exp, Complex.mul_re]

/-- Literal free flight from any subspace of the physical screened amplitude space. -/
def movingFreeFlight (V : Submodule ℂ amplitudeSpace) (t : ℝ) : V →L[ℂ] amplitudeSpace :=
  movingSymbolMultiply V (movingFlightSymbol t)

/-- The continuous linear map acts by the canonical amplitude-level free flight. -/
theorem movingFreeFlight_apply (V : Submodule ℂ amplitudeSpace) (t : ℝ) (u : V) :
    movingFreeFlight V t u = amplitudePoint (freeFlight_valid t (rep_valid u.val)) := by
  apply Subtype.ext
  apply frameRep_ext
  exact (movingSymbolMultiply_rep V (movingFlightSymbol t) u).trans
    (frameRep_ampLp (freeFlight_valid t (rep_valid u.val))).symm

theorem movingFreeFlight_isometry (V : Submodule ℂ amplitudeSpace) (t : ℝ) :
    Isometry (movingFreeFlight V t) := by
  apply (AddMonoidHomClass.isometry_iff_norm (movingFreeFlight V t)).mpr
  intro u
  change ‖legMultiply (movingSymbol_memLp (movingFlightSymbol t)) (u.val : RealFrameAmbient)‖ =
    ‖(u.val : RealFrameAmbient)‖
  have h := legMultiply_ae (movingSymbol_memLp (movingFlightSymbol t)) (u.val : RealFrameAmbient)
  have hnorm : ∀ᵐ k ∂volume,
      ‖legMultiply (movingSymbol_memLp (movingFlightSymbol t)) (u.val : RealFrameAmbient) k‖ =
        ‖(u.val : RealFrameAmbient) k‖ := by
    filter_upwards [h] with k hk
    rw [hk, norm_smul, movingFlightSymbol_norm, one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ hk => hk.le))
    (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ hk => hk.ge))

private def movingFreeSymbol (B : ℝ) : Symbol :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun k => -Complex.I * (min ‖k‖ |B| : ℝ)) (by fun_prop) |B| fun k => by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_min (norm_nonneg _) (abs_nonneg _))]
      exact min_le_right _ _

private def movingSymbolEval (k : Space3) : Symbol →+* ℂ where
  toFun f := f k
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem movingFreeSymbol_exp (B t : ℝ) (k : Space3) :
    NormedSpace.exp (t • movingFreeSymbol B) k =
      Complex.exp (-Complex.I * (t * min ‖k‖ |B| : ℝ)) := by
  have h := NormedSpace.map_exp (movingSymbolEval k)
    (BoundedContinuousFunction.evalCLM ℂ k).continuous (t • movingFreeSymbol B)
  rw [← Complex.exp_eq_exp_ℂ] at h
  change NormedSpace.exp (t • movingFreeSymbol B) k =
    Complex.exp (t • (-Complex.I * (min ‖k‖ |B| : ℝ))) at h
  rw [h, RCLike.real_smul_eq_coe_smul (K := ℂ) t, smul_eq_mul, Complex.ofReal_mul]
  simp only [neg_mul, mul_neg]
  exact congrArg (fun z : ℂ => Complex.exp (-z))
    (mul_left_comm (t : ℂ) Complex.I (min ‖k‖ |B| : ℝ))

private theorem movingFreeFlight_eq_exp (V : Submodule ℂ amplitudeSpace) {B : ℝ} (hB : 0 ≤ B)
    (hBand : ∀ u : V, ∀ᵐ k ∂volume, B < ‖k‖ → rep u.val k = 0) :
    movingFreeFlight V = fun t =>
      movingSymbolMultiplyL V (NormedSpace.exp (t • movingFreeSymbol B)) := by
  funext t
  ext1 u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [movingSymbolMultiply_rep V (movingFlightSymbol t) u,
    movingSymbolMultiply_rep V (NormedSpace.exp (t • movingFreeSymbol B)) u, hBand u]
    with k hf he hk
  change rep (movingFreeFlight V t u) k =
    rep (movingSymbolMultiply V (NormedSpace.exp (t • movingFreeSymbol B)) u) k
  rw [show rep (movingFreeFlight V t u) k = _ from hf, he, movingFreeSymbol_exp]
  by_cases h : ‖k‖ ≤ B
  · rw [abs_of_nonneg hB, min_eq_left h]
    rfl
  · rw [hk (lt_of_not_ge h), smul_zero, smul_zero]

/-- A common spectral ceiling gives smoothness in the operator norm on the entire real line. -/
theorem movingFreeFlight_contDiff (V : Submodule ℂ amplitudeSpace) {B : ℝ} (hB : 0 ≤ B)
    (hBand : ∀ u : V, ∀ᵐ k ∂volume, B < ‖k‖ → rep u.val k = 0) :
    ContDiff ℝ ∞ (movingFreeFlight V) := by
  rw [movingFreeFlight_eq_exp V hB hBand]
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Symbol → Symbol) :=
    (show AnalyticOnNhd ℝ NormedSpace.exp Set.univ from
      fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiff
  exact (movingSymbolMultiplyL V).contDiff.comp (hexp.comp (contDiff_id.smul contDiff_const))

private theorem movingFreeFlight_deriv (V : Submodule ℂ amplitudeSpace) {B : ℝ} (hB : 0 ≤ B)
    (hBand : ∀ u : V, ∀ᵐ k ∂volume, B < ‖k‖ → rep u.val k = 0) (t : ℝ) :
    deriv (movingFreeFlight V) t = movingSymbolMultiply V
      (movingFreeSymbol B * NormedSpace.exp (t • movingFreeSymbol B)) := by
  rw [movingFreeFlight_eq_exp V hB hBand]
  exact ((movingSymbolMultiplyL V).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (movingFreeSymbol B) t)).deriv

/-- The speed of the free-flight map is bounded by the physical momentum ceiling. -/
theorem movingFreeFlight_deriv_norm_le (V : Submodule ℂ amplitudeSpace) {B : ℝ} (hB : 0 ≤ B)
    (hBand : ∀ u : V, ∀ᵐ k ∂volume, B < ‖k‖ → rep u.val k = 0) (t : ℝ) :
    ‖deriv (movingFreeFlight V) t‖ ≤ B := by
  rw [movingFreeFlight_deriv V hB hBand t]
  apply (movingSymbolMultiply_norm _ _).trans
  apply (BoundedContinuousFunction.norm_le hB).mpr
  intro k
  rw [BoundedContinuousFunction.mul_apply, norm_mul, movingFreeSymbol_exp,
    Complex.norm_exp, Complex.mul_re]
  simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.ofReal_im, mul_zero, zero_mul,
    sub_self, Real.exp_zero, mul_one]
  change ‖-Complex.I * (min ‖k‖ |B| : ℝ)‖ ≤ B
  rw [abs_of_nonneg hB, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (le_min (norm_nonneg _) hB)]
  exact min_le_right _ _

end QG.Scalar.Records.OldRegister
