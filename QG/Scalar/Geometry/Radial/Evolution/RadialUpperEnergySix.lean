import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedEnergySix
import QG.Scalar.Geometry.Radial.Evolution.RadialUpperContinuation
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity

/-! The cutoff-uniform low orders of the literal upper-only trajectories. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_toEnergy_toAmp from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private bounded_mul_amplitude from QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity
open private smoothEnergy_congr from QG.Scalar.Geometry.Flow.FlowSelection

set_option maxHeartbeats 1000000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_taper_xNorm_le {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) {y : Amp} {j : ℕ} (hy : X j y) :
    xNorm j (weightedAmp y χ) ≤ xNorm j y := by
  have h : xWeight j (weightedAmp y χ) = weightedAmp (xWeight j y) χ := by
    funext k
    exact smul_comm _ _ _
  rw [xNorm,xNorm,h]
  exact (bounded_mul_amplitude hy hχM (fun k => (abs_of_nonneg (hχ k).1).trans_le (hχ k).2)).2

/-- Every literal upper-cutoff path of the selected generator has a uniform
order-six bound, which also supplies the lower orders of the uncut-limit
energy premise. The generator is supplied on the smooth Fourier domain. -/
theorem radial_upper_taper_energy_through_six
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (L : ℝ → Amp → Amp)
    (hL : ∀ s ∈ Icc (-T) T, ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y))) :
    ∃ K ≥ (0 : ℝ), ∀ (m : ℕ), m ≤ 6 → ∀ (n : ℕ) (u : ℝ → Amp) (x : Amp),
      X 6 x → u 0 =ᵐ[volume] (radialUpperRegularizer n).amp x →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-T) T,
        HasDerivAt (fun r => coordinates 6 (u r))
          (coordinates 6 ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-T) T, xNorm m (u s) ≤ K * xNorm 6 x := by
  obtain ⟨C,hC,hχC⟩ := radialUpperTaper_difference_weighted
  obtain ⟨B,hB,hEnergy⟩ := radial_tapered_orderSix_signed_bound A d hT hC.le
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun m hm n u x hx hInit hU hDiff s hs => ?_⟩
  let χ := radialUpperTaper (n+1)
  have hχM : Measurable χ := (radialUpperTaper_smooth _).continuous.measurable
  have hχ := radialUpperTaper_mem ((n : ℝ)+1)
  have hEven (k : Space3) : χ (-k) = χ k := by simp [χ,radialUpperTaper]
  have hχBound := hχC ((n : ℝ)+1) (by positivity)
  let w (r : ℝ) := toAmp units (u r)
  let v (r : ℝ) := L r ((radialUpperRegularizer n).amp (u r))
  have he (r) : toEnergy units (w r) =ᵐ[volume] u r := radial_toEnergy_toAmp _
  have hw (r) : SmoothEnergy (toEnergy units (w r)) := (smoothEnergy_congr (he r)).mpr (hU r)
  have hTaper (r) : weightedAmp (toEnergy units (w r)) χ =ᵐ[volume] (radialUpperRegularizer n).amp (u r) := by
    rw [radialUpperRegularizer_amp]
    filter_upwards [he r] with k hk
    rw [weightedAmp,weightedAmp,hk]
  have hTc (r) : SmoothEnergy ((radialUpperRegularizer n).amp (u r)) :=
    ((radialUpperRegularizer n).supported (hU r 0)).1
  have hEq (r) (hr : r ∈ Icc (-T) T) :
      SmoothEnergy (toEnergy units (w r)) ∧ SmoothEnergy (v r) ∧
      RadialAffinePhaseRate A (d+r) (weightedAmp (toEnergy units (w r)) χ) (coordinates 6 (v r)) ∧
      HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (coordinates 6 (weightedAmp (v r) χ)) r := by
    obtain ⟨hv,hRate⟩ := hL r hr _ (hTc r)
    refine ⟨hw r,hv,radial_affine_phase_rate_congr (hTc r)
      ((smoothEnergy_congr (hTaper r)).mpr (hTc r)) (hTaper r).symm hRate,?_⟩
    have hd := hDiff r hr
    rw [radialUpperRegularizer_amp] at hd
    have hCoord : (fun t => coordinates 6 (toEnergy units (w t))) = fun t => coordinates 6 (u t) :=
      funext fun t => SmallBranch.coordinates_congr (hw t 6) (hU t 6) (he t)
    rw [hCoord]
    exact hd
  have h := hEnergy χ hχM hχ hEven hχBound w v hEq s hs
  rw [QG.Scalar.Geometry.xNorm_eq_of_ae 6 (he s),QG.Scalar.Geometry.xNorm_eq_of_ae 6
    ((he 0).trans (hInit.trans (EventuallyEq.of_eq (radialUpperRegularizer_amp n x))))] at h
  have hx₀ := radial_taper_xNorm_le hχM hχ hx
  have h₆ : xNorm 6 (u s) ≤ Real.sqrt B * xNorm 6 x := by
    apply (sq_le_sq₀ (xNorm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg _ _))).mp
    rw [mul_pow,Real.sq_sqrt hB]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hx₀ 2) hB)
  exact ((lower_X hm (hU s 6)).2).trans h₆

end QG.Scalar.Geometry.Dirichlet
