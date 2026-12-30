import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedEnergyAtOrder
import QG.Scalar.Geometry.Radial.Regularity.RadialHigherAffineCommutator
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePairAtOrder
import QG.Scalar.Geometry.Radial.Evolution.RadialUpperEnergySix

/-! The signed cutoff-uniform energy of the original projected ADM equation. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

open private radial_taper_xNorm_le from QG.Scalar.Geometry.Radial.Evolution.RadialUpperEnergySix
open private radial_toEnergy_toAmp from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private smoothEnergy_congr from QG.Scalar.Geometry.Flow.FlowSelection

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- At each fixed order at least six the selected signed affine equation
has a common energy bound for real even tapers with a common weighted
symbol-difference bound. Both input and output use the same taper. -/
theorem radial_tapered_signed_energy_at_order
    (A : Canonical.BH.Continuation g J) (d : ℝ) {order : ℕ} (hm : 6 ≤ order) {T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) :
    ∃ L ≥ (0 : ℝ), ∀ (χ : Space3 → ℝ), Measurable χ →
      (∀ k, χ k ∈ Icc 0 1) → (∀ k, χ (-k) = χ k) →
      (∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
        ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖) →
      ∀ (w v : ℝ → Amp),
        (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧ SmoothEnergy (v s) ∧
          RadialAffinePhaseRate A (d+s) (weightedAmp (toEnergy units (w s)) χ) (coordinates 6 (v s)) ∧
          HasDerivAt (fun r => coordinates order (toEnergy units (w r)))
            (coordinates order (weightedAmp (v s) χ)) s) →
      ∀ s ∈ Icc (-T) T, xNorm order (toEnergy units (w s)) ^ 2 ≤
        L * xNorm order (toEnergy units (w 0)) ^ 2 :=
  radial_tapered_energy_at_order_of_pairing order A d hT
    (radial_selected_rate_pair_bound_at_order A isCompact_Icc hm)
    (radial_affine_taper_commutator_at_order A isCompact_Icc hm hC)

/-- Every literal upper-cutoff path has a bound in the same fixed order,
with one constant independent of the cutoff and input. The generator
is supplied on the smooth Fourier domain. -/
theorem radial_upper_taper_energy_at_order
    (A : Canonical.BH.Continuation g J) (d : ℝ) {m : ℕ} (hm : 6 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (L : ℝ → Amp → Amp)
    (hL : ∀ s ∈ Icc (-T) T, ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y))) :
    ∃ K ≥ (0 : ℝ), ∀ (n : ℕ) (u : ℝ → Amp) (x : Amp),
      X m x → u 0 =ᵐ[volume] (radialUpperRegularizer n).amp x →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-T) T,
        HasDerivAt (fun r => coordinates m (u r))
          (coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-T) T, xNorm m (u s) ≤ K * xNorm m x := by
  obtain ⟨C,hC,hχC⟩ := radialUpperTaper_difference_weighted
  obtain ⟨B,hB,hEnergy⟩ := radial_tapered_signed_energy_at_order A d hm hT hC.le
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun n u x hx hInit hU hDiff s hs => ?_⟩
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
      HasDerivAt (fun t => coordinates m (toEnergy units (w t))) (coordinates m (weightedAmp (v r) χ)) r := by
    obtain ⟨hv,hRate⟩ := hL r hr _ (hTc r)
    refine ⟨hw r,hv,radial_affine_phase_rate_congr (hTc r)
      ((smoothEnergy_congr (hTaper r)).mpr (hTc r)) (hTaper r).symm hRate,?_⟩
    have hd := hDiff r hr
    rw [radialUpperRegularizer_amp] at hd
    have hCoord : (fun t => coordinates m (toEnergy units (w t))) = fun t => coordinates m (u t) :=
      funext fun t => SmallBranch.coordinates_congr (hw t m) (hU t m) (he t)
    rw [hCoord]
    exact hd
  have h := hEnergy χ hχM hχ hEven hχBound w v hEq s hs
  rw [QG.Scalar.Geometry.xNorm_eq_of_ae m (he s),QG.Scalar.Geometry.xNorm_eq_of_ae m
    ((he 0).trans (hInit.trans (EventuallyEq.of_eq (radialUpperRegularizer_amp n x))))] at h
  have hx₀ := radial_taper_xNorm_le hχM hχ hx
  have hBound : xNorm m (u s) ≤ Real.sqrt B * xNorm m x := by
    apply (sq_le_sq₀ (xNorm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _) (xNorm_nonneg _ _))).mp
    rw [mul_pow,Real.sq_sqrt hB]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hx₀ 2) hB)
  exact hBound

end QG.Scalar.Geometry.Dirichlet
