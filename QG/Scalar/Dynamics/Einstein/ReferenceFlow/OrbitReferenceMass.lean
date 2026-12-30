import QG.Canonical.Evolution
import QG.Scalar.Geometry.Dirichlet.RelativeSlope
import QG.Scalar.Geometry.Flow.ScaleInterpolation
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

/-! Relative comparison of the conserved energy and the squared sheared amplitude norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry (lower_X x_smul xNorm_smul xNorm_nonneg x_zero xNorm_zero)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X pair_sub_left x_sub)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre)
open private remainder_eq_half from QG.Scalar.Geometry.Dirichlet.RelativeSlope
open private xNorm_interp_two from QG.Scalar.Geometry.Flow.ScaleInterpolation

set_option autoImplicit false

private theorem orbit_reference_paired_slope {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {y : Amp} (hy : X 2 y) {t : ℝ}
    (ht : inBall e.radius (t • y)) :
    ∃ d, HasDerivAt (fun s : ℝ => (pairAmp (e.grad (s • y)) y).re) d t ∧
      |d - normAmp y ^ 2| ≤ e.bound * xNorm 2 (t • y) * normAmp y ^ 2 := by
  let g (s : ℝ) := (pairAmp (e.grad (s • y)) y).re
  have hyA := (amplitude_norm_of_X hy).1
  have hg₀ := (amplitude_norm_of_X (e.analytic (t • y) ht).1).1
  obtain ⟨v, hv, hError⟩ := (e.slope (t • y) ht y hy).2
  let q (a : ℝ) := a⁻¹ • (e.grad (t • y + a • y) - e.grad (t • y))
  change L2Limit (𝓝[≠] 0) q v at hv
  have hPair : Tendsto (fun a => (pairAmp (q a) y).re) (𝓝[≠] 0) (𝓝 (pairAmp v y).re) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hNorm := hv.2.2.mul_const (normAmp y)
    rw [zero_mul] at hNorm
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hNorm
    filter_upwards [hv.2.1] with a ha
    rw [Real.norm_eq_abs, ← Complex.sub_re, ← pair_sub_left ha hv.1 hyA]
    exact (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_sub ha hv.1) hyA)
  have hNear : ∀ᶠ a : ℝ in 𝓝[≠] 0, inBall e.radius ((t + a) • y) := by
    have hCont : Continuous (fun a : ℝ => |t + a| * xNorm 2 y) :=
      (continuous_const.add continuous_id).abs.mul continuous_const
    have hAtZero : |t + 0| * xNorm 2 y < e.radius := by
      simpa only [add_zero, xNorm_smul t hy] using ht.2
    filter_upwards [(hCont.continuousAt.eventually_lt_const hAtZero).filter_mono
      nhdsWithin_le_nhds] with a ha
    exact ⟨x_smul (t + a) hy, by simpa only [xNorm_smul (t + a) hy] using ha⟩
  have hg : HasDerivAt g (pairAmp v y).re t := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    refine hPair.congr' ?_
    filter_upwards [hNear] with a ha
    have hg₁ := (amplitude_norm_of_X (e.analytic ((t + a) • y) ha).1).1
    change (pairAmp (((a⁻¹ : ℝ) : ℂ) • (e.grad (t • y + a • y) - e.grad (t • y))) y).re =
      a⁻¹ * ((pairAmp (e.grad ((t + a) • y)) y).re - (pairAmp (e.grad (t • y)) y).re)
    rw [← add_smul, pair_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      pair_sub_left hg₁ hg₀ hyA, Complex.sub_re]
  refine ⟨(pairAmp v y).re, hg, ?_⟩
  have hSelf : (pairAmp y y).re = normAmp y ^ 2 := by
    rw [pair_norm_sq hyA, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hSelf, ← Complex.sub_re, ← pair_sub_left hv.1 hyA hyA]
  calc
    _ ≤ ‖pairAmp (v - y) y‖ := Complex.abs_re_le_norm _
    _ ≤ normAmp (v - y) * normAmp y := pair_bound (amplitude_sub hv.1 hyA) hyA
    _ ≤ (e.bound * xNorm 2 (t • y) * normAmp y) * normAmp y :=
      mul_le_mul_of_nonneg_right hError (Real.sqrt_nonneg _)
    _ = _ := by rw [hSelf]; ring

private theorem orbit_reference_energy_quadratic {c : Constants} {C : Chart c}
    (e : Canonical.Evolution C) {y : Amp} (hy : inBall e.radius y) :
    |e.E y - normAmp y ^ 2| ≤ e.bound * xNorm 2 y * normAmp y ^ 2 := by
  have hyA := (amplitude_norm_of_X hy.1).1
  have hBound : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  have hRayNorm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : xNorm 2 (t • y) ≤ xNorm 2 y := by
    rw [xNorm_smul t hy.1, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (xNorm_nonneg _ _) ht.2
  have hRayBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : inBall e.radius (t • y) :=
    ⟨x_smul t hy.1, (hRayNorm ht).trans_lt hy.2⟩
  let g (t : ℝ) := (pairAmp (e.grad (t • y)) y).re
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => e.E (s • y)) (2 * g t) t := by
    have hLocal := (e.slope (t • y) (hRayBall t ht) y hy.1).1
    have hShift : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hRay (s : ℝ) : t • y + (s - t) • y = s • y := by
      rw [← add_smul, show t + (s - t) = s by ring]
    simpa only [Function.comp_def, hRay, g, mul_one] using
      hLocal.comp_of_eq t hShift (sub_self t).symm
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (deriv g t) t ∧
      |deriv g t - normAmp y ^ 2| ≤ e.bound * xNorm 2 y * normAmp y ^ 2 := by
    obtain ⟨d, hd, hError⟩ := orbit_reference_paired_slope e hy.1 (hRayBall t ht)
    have hd' : HasDerivAt g d t := hd
    rw [hd'.deriv]
    exact ⟨hd', hError.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRayNorm ht) hBound) (sq_nonneg _))⟩
  have hZeroBall : inBall e.radius (0 : Amp) :=
    ⟨x_zero _, by simpa only [xNorm_zero] using e.positive.1⟩
  obtain ⟨hGrad, hSize, _⟩ := e.analytic 0 hZeroBall
  rw [xNorm_zero, mul_zero] at hSize
  have hZeroEnergy : e.E 0 = 0 := by
    exact abs_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_right (xNorm_nonneg 2 (e.grad 0))).trans hSize) (abs_nonneg _))
  have hGradNorm : normAmp (e.grad 0) = 0 := by
    apply le_antisymm ?_ (Real.sqrt_nonneg _)
    exact (amplitude_norm_of_X hGrad).2.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hSize)
  have hG₀ : g 0 = 0 := by
    change (pairAmp (e.grad ((0 : ℝ) • y)) y).re = 0
    rw [zero_smul]
    have hp := (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_norm_of_X hGrad).1 hyA)
    rw [hGradNorm, zero_mul] at hp
    exact abs_eq_zero.mp (le_antisymm hp (abs_nonneg _))
  obtain ⟨t, ht, hRem⟩ := remainder_eq_half hF
    (fun t ht => ((hG t ht).1.const_mul 2))
  simp only [one_smul, zero_smul, hZeroEnergy, hG₀, mul_zero, sub_zero] at hRem
  have hEnergy : e.E y = deriv g t := by linarith only [hRem]
  rw [hEnergy]
  exact (hG t (Ioo_subset_Icc_self ht)).2

/-- On a small smooth ball the conserved energy and the squared sheared mass differ
by at most `1/512` times the squared sheared mass. -/
theorem orbit_reference_mass {c : Constants} {C : Chart c} (e : Canonical.Evolution C) :
    ∃ δ > (0 : ℝ), ∀ {y : Amp}, SmoothEnergy y → xNorm 6 y ≤ δ →
      |e.E y - normAmp (newtonStrongCentre c y) ^ 2| ≤
        (1/512) * normAmp (newtonStrongCentre c y) ^ 2 := by
  obtain ⟨M, hM, hCentre⟩ := newton_strong_centre c
  have hBound : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  let K := e.bound + M + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let δ := min (e.radius / 2) ((1/4096 : ℝ) / K)
  have hδ : 0 < δ := lt_min (half_pos e.positive.1) (div_pos (by norm_num) hK)
  have hδK : K * δ ≤ 1/4096 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  have hδEnergy : e.bound * δ ≤ 1/4096 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hM]) hδ.le).trans hδK
  have hδShear : M * δ ≤ 1/4096 :=
    (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hBound]) hδ.le).trans hδK
  refine ⟨δ, hδ, ?_⟩
  intro y hy hySmall
  let q := newtonStrongCentre c y
  let A := normAmp y
  let B := normAmp q
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hTwo : xNorm 2 y ≤ δ := (lower_X (by decide : 2 ≤ 6) (hy 6)).2.trans hySmall
  have hFour : xNorm 4 y ≤ δ := (lower_X (by decide : 4 ≤ 6) (hy 6)).2.trans hySmall
  have hBall : inBall e.radius y :=
    ⟨hy 2, hTwo.trans_lt ((min_le_left _ _).trans_lt (half_lt_self e.positive.1))⟩
  have hEnergy : |e.E y - A ^ 2| ≤ (1/4096) * A ^ 2 :=
    (orbit_reference_energy_quadratic e hBall).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hTwo hBound).trans hδEnergy) (sq_nonneg _))
  obtain ⟨hq, _, hDiff⟩ := hCentre (hy 2)
  have hqAmp := (amplitude_norm_of_X hq).1
  have hyAmp := (amplitude_norm_of_X (hy 2)).1
  have hInterp : xNorm 2 y ^ 2 ≤ A * δ :=
    (xNorm_interp_two (m := 2) hy).trans (mul_le_mul_of_nonneg_left hFour hA)
  have hShear : |B - A| ≤ (1/4096) * A := by
    calc
      _ ≤ normAmp (q - y) := by
        dsimp only [A, B]
        rw [← ampLp_norm hqAmp, ← ampLp_norm hyAmp,
          ← ampLp_norm (amplitude_sub hqAmp hyAmp), ampLp_sub hqAmp hyAmp]
        exact abs_norm_sub_norm_le _ _
      _ ≤ xNorm 2 (q - y) := (amplitude_norm_of_X (x_sub hq (hy 2))).2
      _ ≤ M * (A * δ) := hDiff.trans (mul_le_mul_of_nonneg_left hInterp hM)
      _ = (M * δ) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδShear hA
  have hUpper : B ≤ 2 * A := by linarith only [(abs_le.mp hShear).2, hA]
  have hLower : (3/4 : ℝ) * A ≤ B := by linarith only [(abs_le.mp hShear).1, hA]
  have hCompare : A ^ 2 ≤ 2 * B ^ 2 := by
    have hSq := pow_le_pow_left₀ (show 0 ≤ (3/4 : ℝ) * A by positivity) hLower 2
    rw [mul_pow] at hSq
    nlinarith only [hSq, sq_nonneg A]
  have hSquares : |A ^ 2 - B ^ 2| ≤ (3/4096) * A ^ 2 := by
    rw [show A ^ 2 - B ^ 2 = (A - B) * (A + B) by ring, abs_mul, abs_sub_comm A B,
      abs_of_nonneg (add_nonneg hA hB)]
    calc
      _ ≤ ((1/4096) * A) * (3 * A) := mul_le_mul hShear (by linarith only [hUpper])
        (add_nonneg hA hB) (by positivity)
      _ = _ := by ring
  change |e.E y - B ^ 2| ≤ (1/512) * B ^ 2
  calc
    _ = |(e.E y - A ^ 2) + (A ^ 2 - B ^ 2)| := by congr 1; ring
    _ ≤ |e.E y - A ^ 2| + |A ^ 2 - B ^ 2| := abs_add_le _ _
    _ ≤ (1/4096) * A ^ 2 + (3/4096) * A ^ 2 := add_le_add hEnergy hSquares
    _ ≤ _ := by linarith only [hCompare]

end QG.Scalar.Dynamics.Einstein
