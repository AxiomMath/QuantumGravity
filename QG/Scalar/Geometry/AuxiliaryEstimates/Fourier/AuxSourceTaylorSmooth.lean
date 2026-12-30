import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTaylor
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Analytic.Constructions

/-! Smoothness and density identification for the concrete ADM coefficient
substitution, in the original weighted harmonic L¹ source norm. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem summable_shifted_norm_pow (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {r : ℝ≥0} (hr₀ : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius) :
    Summable (fun n : ℕ => ‖p (n + 1)‖ * (r : ℝ) ^ n) := by
  have hs := (p.summable_norm_mul_pow hrp).comp_injective
    (i := fun n : ℕ => n + 1) (fun _ _ he => Nat.add_right_cancel he)
  refine (hs.mul_right ((r : ℝ)⁻¹)).congr fun n => ?_
  simp only [Function.comp_def, pow_succ, mul_assoc]
  rw [mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hr₀.ne'), mul_one]

/-- Every norm inside the coordinate majorant radius is inside the
Banach-valued substitution radius. -/
theorem lt_sourceTaylorExpansion_radius (s : ℕ) (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {b : ℝ≥0∞} (hbf : b < (∞ : ℝ≥0∞)) {r : ℝ≥0} (hr₀ : 0 < r)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (hb : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * b) < (r : ℝ≥0∞)) :
    b < (sourceTaylorExpansion s (coordinateTaylorCoefficient p)).radius := by
  let C : ℝ≥0∞ := normalizedProductConstant s * (Fintype.card ι : ℝ≥0∞)
  have hCf : C < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top) (by simp)
  have h₁ : C.toReal * b.toReal < (r : ℝ) := by
    have h := (ENNReal.toReal_lt_toReal (ENNReal.mul_lt_top hCf hbf).ne ENNReal.coe_ne_top).mpr
      (show C * b < (r : ℝ≥0∞) by simpa only [C, mul_assoc] using hb)
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have hopen : IsOpen {x : ℝ | C.toReal * x < (r : ℝ)} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hopen b.toReal h₁
  let B : ℝ≥0 := ⟨b.toReal + δ / 2, by positivity⟩
  have hB : C.toReal * (B : ℝ) < (r : ℝ) := by
    apply hBall
    change dist (b.toReal + δ / 2) b.toReal < δ
    rw [Real.dist_eq]
    have he : b.toReal + δ / 2 - b.toReal = δ / 2 := by ring
    rw [he, abs_of_pos (by positivity)]
    linarith
  have hbB : b < (B : ℝ≥0∞) :=
    (ENNReal.toReal_lt_toReal hbf.ne ENNReal.coe_ne_top).mp (by
      rw [ENNReal.coe_toReal]
      change b.toReal < b.toReal + δ / 2
      linarith)
  refine hbB.trans_le (le_radius_sourceTaylorExpansion s _ (fun n => ‖p (n + 1)‖)
    (fun n w => ?_) ?_)
  · simpa only [coordinateTaylorCoefficient, ← ofReal_norm, Complex.norm_real,
      ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using coordinateTaylorCoefficient_bound p ⟨n, w⟩
  · refine (summable_shifted_norm_pow p hr₀ hrp).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    rw [← mul_comm (normalizedProductConstant s).toReal, ← ENNReal.toReal_natCast,
      ← ENNReal.toReal_mul]
    exact hB.le

/-- On the strict coefficient ball, the smooth graph-space formula for a
coefficient has the density used by the existing Fourier residual. -/
theorem sourceTaylorSum_smooth_and_density (s : ℕ) (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    (f : ι → HarmonicLp 1) {r : ℝ≥0} (hr₀ : 0 < r)
    (hrp : (r : ℝ≥0∞) < p.radius)
    (hf : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * ‖f‖ₑ) < (r : ℝ≥0∞)) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (sourceTaylorExpansion s (coordinateTaylorCoefficient p)).sum f ∧
      ∀ l, sourceDensity s ((sourceTaylorExpansion s (coordinateTaylorCoefficient p)).sum f) l =ᵐ[volume]
        modeTaylorSeries (coordinateTaylorCoefficient p) (fun i => sourceDensity s (f i)) l := by
  let P := sourceTaylorExpansion s (coordinateTaylorCoefficient p)
  have hrad : ‖f‖ₑ < P.radius := lt_sourceTaylorExpansion_radius s p enorm_lt_top hr₀ hrp hf
  have ha := (P.hasFPowerSeriesOnBall (bot_le.trans_lt hrad)).analyticAt_of_mem
    (mem_eball_zero_iff.mpr hrad)
  refine ⟨(ha.restrictScalars (𝕜 := ℝ)).contDiffAt, fun l => ?_⟩
  apply sourceDensity_sourceTaylorExpansion_sum
  refine coordinateTaylorMajorant_lt_top s p (h := ‖f‖ₑ) (fun i => ?_) enorm_lt_top hf.le hr₀ hrp
  rw [modeSourceNorm_sourceDensity s]
  exact enorm_le_iff_norm_le.mpr (norm_le_pi_norm f i)

end QG.Scalar.Geometry.AuxiliaryPrice
