import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinBumpBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The expanding translated position multiplier converges on fixed L² inputs
and is eventually the identity on the range of each earlier multiplier. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering
open private positionBump_compactSupport positionBump_abs_le_one from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev Position := Lp (PiLp 2 (fun _ : Component => ℂ)) 2 (volume : Measure Space3)

theorem newton_bump_bound :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (A : ℝ), 1 ≤ A → ∀ b : Space3,
      trialEinsteinMultiplierBound (trialEinsteinPositionBump trialPositionBump A b) U :=
  trialEinsteinPositionBump_multiplier_uniform (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one

private theorem bump_one_of_le {A : ℝ} (hA : 0 < A) {b x : Space3} (hx : ‖x - b‖ ≤ A) :
    trialEinsteinPositionBump trialPositionBump A b x = 1 := by
  apply trialPositionBump_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul]
  exact (div_le_one hA).mpr hx

private theorem bump_zero_of_le {A : ℝ} (hA : 0 < A) {b x : Space3} (hx : 2 * A ≤ ‖x - b‖) :
    trialEinsteinPositionBump trialPositionBump A b x = 0 := by
  apply trialPositionBump_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hA).mpr hx

/-- Expanding smooth windows tend strongly to the identity. For each
fixed earlier window they are eventually exactly the identity on its range. -/
theorem newton_bump_limit (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n) (hAt : Tendsto A atTop atTop)
    (b : Space3) :
    let B (n : ℕ) (p : Position) :=
      trialEinsteinCenterMultiply (trialEinsteinPositionBump trialPositionBump (A n) b) p
    (∀ p, Tendsto (fun n => B n p) atTop (𝓝 p)) ∧
      ∀ m, ∀ᶠ n in atTop, ∀ p, B n (B m p) = B m p := by
  intro B
  let f (n : ℕ) := trialEinsteinPositionBump trialPositionBump (A n) b
  obtain ⟨U, _, hU⟩ := newton_bump_bound
  have hMult (n : ℕ) : trialEinsteinMultiplierBound (f n) U := hU (A n) (hA n) b
  have hPos (n : ℕ) : 0 < A n := zero_lt_one.trans_le (hA n)
  have hRep (n : ℕ) (p : Position) : ⇑(B n p) =ᵐ[volume] fun x => f n x • p x :=
    trialEinsteinCenterMultiply_ae (hMult n) p
  refine ⟨?_, ?_⟩
  · intro p
    let d (n : ℕ) (x : Space3) := (f n x - 1) • p x
    have hD (n : ℕ) : ⇑(B n p - p) =ᵐ[volume] d n := by
      filter_upwards [Lp.coeFn_sub (B n p) p, hRep n p] with x hx hBx
      rw [hx, Pi.sub_apply, hBx]
      dsimp only [d]
      rw [sub_smul, one_smul]
    have hSq (n : ℕ) : ‖B n p - p‖ ^ 2 = ∫ x, ‖d n x‖ ^ 2 := by
      have hd := (memLp_congr_ae (hD n)).mp (Lp.memLp (B n p - p))
      have he : B n p - p = hd.toLp (d n) := Lp.ext ((hD n).trans hd.coeFn_toLp.symm)
      rw [he, toLp_norm_sq]
    have hInt : Tendsto (fun n => ∫ x, ‖d n x‖ ^ 2) atTop (𝓝 0) := by
      have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => ‖d n x‖ ^ 2) volume :=
        (((hMult n).1.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).smul
          (Lp.aestronglyMeasurable p)).norm.pow 2
      have hBound (n : ℕ) (x : Space3) : ‖‖d n x‖ ^ 2‖ ≤ ‖p x‖ ^ 2 := by
        have hf := trialPositionBump_range ((A n)⁻¹ • (x - b))
        change f n x ∈ Set.Icc 0 1 at hf
        have hNorm : ‖f n x - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hf.2)]
          linarith [hf.1]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        dsimp only [d]
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)).trans_eq (one_mul _)
      have hZero : ∀ᵐ x ∂volume, Tendsto (fun n => ‖d n x‖ ^ 2) atTop (𝓝 ((fun _ => (0 : ℝ)) x)) := by
        apply ae_of_all
        intro x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hAt.eventually_ge_atTop ‖x - b‖] with n hn
        have hf : f n x = 1 := bump_one_of_le (hPos n) hn
        simp [d, hf]
      simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hMeas) (Eventually.of_forall fun n => ae_of_all _ (hBound n))
        ((Lp.memLp p).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) hZero
    have hNorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hInt
    change Tendsto (fun n => Real.sqrt (∫ x, ‖d n x‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hNorm
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [← hSq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hNorm
  · intro m
    filter_upwards [hAt.eventually_ge_atTop (2 * A m)] with n hn
    intro p
    apply Lp.ext
    filter_upwards [hRep n (B m p), hRep m p] with x hxN hxM
    rw [hxN, hxM]
    by_cases hx : 2 * A m ≤ ‖x - b‖
    · have hf : f m x = 0 := bump_zero_of_le (hPos m) hx
      simp only [hf, zero_smul, smul_zero]
    · have hf : f n x = 1 := bump_one_of_le (hPos n) ((not_le.mp hx).le.trans hn)
      rw [hf, one_smul]

end QG.Scalar.Fields
