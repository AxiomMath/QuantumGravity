import QG.Scalar.Measurements.Survey.Apparatus.PilotRimShellFormula
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseExpansion
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass

/-! The actual stationary conformal source on the compact support. The
unit lower bound gives convergence without assuming a continuous family
of physical stationary solves in the strength parameter. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel
open QG.ScalarModel.BH (units)
open QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private rimNewtonIntegral_support from QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

theorem rimRegularSolve_profile {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) {R : ℝ} :
    Continuous (fun r : Icc (0 : ℝ) R => ψ r) ∧ ∀ r : Icc (0 : ℝ) R, 1 ≤ ψ r := by
  have hRadius (r : Icc (0 : ℝ) R) : ‖radialPoint r‖ = (r : ℝ) := by
    rcases r.2.1.eq_or_lt with hr | hr
    · simp [← hr, radialPoint]
    · exact norm_radialPoint_of_pos hr
  have hMap : Continuous (fun r : Icc (0 : ℝ) R => radialPoint r) := by
    unfold radialPoint
    exact continuous_subtype_val.smul continuous_const
  have hSpatial := (h.2.2.2.1 0).continuous.comp hMap
  change Continuous (fun r : Icc (0 : ℝ) R => ψ ‖radialPoint r‖) at hSpatial
  rw [show (fun r : Icc (0 : ℝ) R => ψ ‖radialPoint r‖) = _ from
    funext fun r => congrArg ψ (hRadius r)] at hSpatial
  exact ⟨hSpatial, fun r => hRadius r ▸ regularSolve_conformal_ge_one h (radialPoint r)⟩

/-- Restrict the literal shell equation to the fixed compact support.
The reciprocal profile has sup norm at most one for each physical solve. -/
theorem rimRegularSolve_compactConformal {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z) (hθ : 0 ≤ θ.1)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    {R : ℝ} (hR : 0 ≤ R) (hSupp : ∀ s > R, completionProfile χ s = 0) :
    ∃ u Ψ : Profile R, (∀ r, u r = (ψ r)⁻¹) ∧ (∀ r, Ψ r = ψ r) ∧ ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧
      Ψ = 1 + θ.1 • rimNewtonOperator hR (rimNewtonSource χ R θ.2 * u^7) := by
  obtain ⟨hC,hFloor⟩ := rimRegularSolve_profile (R := R) h
  let Ψ : Profile R := ⟨fun r => ψ r,hC⟩
  let u : Profile R := ⟨fun r => (ψ r)⁻¹, hC.inv₀ fun r =>
    (zero_lt_one.trans_le (hFloor r)).ne'⟩
  refine ⟨u,Ψ,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · refine (ContinuousMap.norm_le u zero_le_one).mpr fun r => ?_
    rw [show u r = (ψ r)⁻¹ from rfl,
      Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hFloor r)))]
    exact inv_le_one_of_one_le₀ (hFloor r)
  · apply ContinuousMap.ext
    intro r
    change (ψ r)⁻¹ * ψ r = 1
    exact inv_mul_cancel₀ (zero_lt_one.trans_le (hFloor r)).ne'
  · apply ContinuousMap.ext
    intro r
    change ψ r = 1 + θ.1 * rimNewtonOperator hR (rimNewtonSource χ R θ.2 * u^7) r
    rw [rimNewtonOperator_apply, ← integral_const_mul,
      regularSolve_seed_rimShellFormula hχ hz hθ h r.2.1,
      ← rimNewtonIntegral_support _ (R := R)
        (fun s hs => by simp [radialSource, hSupp s hs])]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [ContinuousMap.mul_apply, ContinuousMap.pow_apply, projIcc_of_mem hR hs,
      rimNewtonSource_apply]
    change _ = θ.1 * (rimShellKernel r s * (radialSource χ θ.2 s * ((ψ s)⁻¹)^7))
    rw [inv_pow, div_eq_mul_inv]
    ring

/-- The original compact inverse conformal factors tend to one on the
physical half-plane. The bound is uniform in radius and only uses the
unit lower bound, the prescribed shell equation and continuity of the source. -/
theorem rimCompact_inverse_tendsto {R c : ℝ} (N : (Profile R) →L[ℝ] Profile R)
    {F : ℝ → Profile R} (hF : ContinuousAt F c)
    {u Ψ : Param → Profile R}
    (hEq : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ‖u p‖ ≤ 1 ∧ u p * Ψ p = 1 ∧ Ψ p = 1 + p.1 • N (F p.2 * u p^7)) :
    Tendsto u (𝓝[{p : Param | 0 < p.1}] ((0,c) : Param)) (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hC : ContinuousAt (fun p : Param => ‖p.1‖ * (‖N‖ * ‖F p.2‖)) (0,c) := by
    have h := hF.comp (continuous_snd.continuousAt (x := ((0,c) : Param)))
    fun_prop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun p : Param => ‖p.1‖ * (‖N‖ * ‖F p.2‖)) ?_
    (by simpa using hC.continuousWithinAt.tendsto)
  filter_upwards [hEq] with p ⟨hNorm,hInv,hShell⟩
  have hDifference : u p - 1 = -(u p * (Ψ p - 1)) := by
    rw [mul_sub, hInv, mul_one, neg_sub]
  have hPow : ‖u p ^ 7‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun r => ?_
    rw [ContinuousMap.pow_apply, Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) ((ContinuousMap.norm_coe_le_norm (u p) r).trans hNorm)
  rw [hDifference, norm_neg]
  calc
    _ ≤ ‖u p‖ * ‖Ψ p - 1‖ := norm_mul_le _ _
    _ ≤ ‖Ψ p - 1‖ := mul_le_of_le_one_left (norm_nonneg _) hNorm
    _ = ‖p.1‖ * ‖N (F p.2 * u p^7)‖ := by
      rw [hShell, add_sub_cancel_left, norm_smul]
    _ ≤ ‖p.1‖ * (‖N‖ * ‖F p.2‖) := by
      refine mul_le_mul_of_nonneg_left ((N.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hPow)) (norm_nonneg N))) (norm_nonneg _)

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
