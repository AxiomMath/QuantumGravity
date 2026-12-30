import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNormalizer

/-! Uniform weighted derivative bounds for the occupation cutoff. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering (step step_smooth step_zero step_one)
open Scattering.ParticleCalibration (beta)

set_option autoImplicit false

private theorem calibration_step_smooth : ContDiff ℝ ∞ step :=
  contDiff_infty.mpr step_smooth

/-- The first step factor makes the reciprocal cutoff smooth also at zero. -/
theorem orbit_calibration_beta_smooth (j a : ℕ) : ContDiff ℝ ∞ (beta j a) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  let P : ℝ := (j : ℝ)^a
  by_cases hs : s = 0
  · subst s
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hCont : ContinuousAt (fun t : ℝ => P * t) 0 := continuousAt_const.mul continuousAt_id
    have hlt : P * (0 : ℝ) < 1 := by simp
    filter_upwards [hCont.eventually (eventually_lt_nhds hlt)] with t ht
    change step (P * t) * step (P / t) = 0
    rw [step_zero _ ht.le, zero_mul]
  · unfold beta
    exact (calibration_step_smooth.contDiffAt.comp s (contDiffAt_const.mul contDiffAt_id)).mul
      (calibration_step_smooth.contDiffAt.comp s (contDiffAt_const.div contDiffAt_id hs))

private theorem step_derivs_zero {t c : ℝ} (h : step =ᶠ[𝓝 t] fun _ => c) :
    deriv step t = 0 ∧ deriv (deriv step) t = 0 := by
  constructor
  · rw [h.deriv_eq, deriv_const]
  · rw [h.deriv.deriv_eq]
    simp

private theorem weighted_step_deriv_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      |t * deriv step t| ≤ K ∧ |t^2 * deriv (deriv step) t| ≤ K := by
  have hd := (contDiff_infty_iff_deriv.mp calibration_step_smooth).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have h₁ : Continuous (fun t => t * deriv step t) := continuous_id.mul hd.continuous
  have h₂ : Continuous (fun t => t^2 * deriv (deriv step) t) :=
    (continuous_id.pow 2).mul hdd.continuous
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn h₂.continuousOn
  let K := max (max K₁ K₂) 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨K, hK, fun t => ?_⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · constructor
    · simpa only [Real.norm_eq_abs] using (hK₁ t ht).trans ((le_max_left K₁ K₂).trans (le_max_left _ 0))
    · simpa only [Real.norm_eq_abs] using (hK₂ t ht).trans ((le_max_right K₁ K₂).trans (le_max_left _ 0))
  have hz : deriv step t = 0 ∧ deriv (deriv step) t = 0 := by
    by_cases hlo : t < 1
    · have h : ∀ᶠ u in 𝓝 t, u < 1 := Iio_mem_nhds hlo
      exact step_derivs_zero (h.mono fun _ hu => step_zero _ hu.le)
    · have hhi : 2 < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt hlo, h⟩)
      have h : ∀ᶠ u in 𝓝 t, 2 < u := Ioi_mem_nhds hhi
      exact step_derivs_zero (h.mono fun _ hu => step_one _ hu.le)
  simpa only [hz.1, hz.2, mul_zero, abs_zero] using And.intro hK hK

private theorem step_abs_le_one (t : ℝ) : |step t| ≤ 1 := by
  unfold step
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem beta_scaled_derivs (j a : ℕ) {s : ℝ} (hs : 0 < s) :
    let P : ℝ := (j : ℝ)^a
    let x := P * s
    let y := P / s
    s * deriv (beta j a) s =
      (x * deriv step x) * step y - step x * (y * deriv step y) ∧
    s^2 * deriv (deriv (beta j a)) s =
      (x^2 * deriv (deriv step) x) * step y -
        2 * (x * deriv step x) * (y * deriv step y) +
        step x * (y^2 * deriv (deriv step) y + 2 * (y * deriv step y)) := by
  let P : ℝ := (j : ℝ)^a
  let L (u : ℝ) := step (P * u)
  let R (u : ℝ) := step (P / u)
  have hStep (u : ℝ) : HasDerivAt step (deriv step u) u :=
    (calibration_step_smooth.differentiable (by simp) u).hasDerivAt
  have hStep' (u : ℝ) : HasDerivAt (deriv step) (deriv (deriv step) u) u :=
    ((contDiff_infty_iff_deriv.mp calibration_step_smooth).2.differentiable (by simp) u).hasDerivAt
  have hNear : ∀ᶠ u in 𝓝 s, 0 < u := Ioi_mem_nhds hs
  have hLinear (u : ℝ) : HasDerivAt (fun v : ℝ => P * v) P u := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul P
  have hRecip (u : ℝ) (hu : u ≠ 0) : HasDerivAt (fun v : ℝ => P / v) (-P / u^2) u := by
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const u P).fun_div (hasDerivAt_id u) hu
  have hRecip' : HasDerivAt (fun v : ℝ => -P / v^2) (2 * P / s^3) s := by
    refine ((hasDerivAt_const s (-P)).fun_div ((hasDerivAt_id s).fun_pow 2)
      (pow_ne_zero 2 hs.ne')).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_sub, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hs.ne']
  have hL (u : ℝ) : HasDerivAt L (deriv step (P * u) * P) u :=
    (hStep (P * u)).comp u (hLinear u)
  have hR (u : ℝ) (hu : u ≠ 0) : HasDerivAt R (deriv step (P / u) * (-P / u^2)) u :=
    (hStep (P / u)).comp u (hRecip u hu)
  have hL' :
      HasDerivAt (deriv L) ((deriv (deriv step) (P * s) * P) * P) s := by
    exact (((hStep' (P * s)).comp s (hLinear s)).mul_const P).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (hL u).deriv)
  have hR' :
      HasDerivAt (deriv R) ((deriv (deriv step) (P / s) * (-P / s^2)) * (-P / s^2) +
        deriv step (P / s) * (2 * P / s^3)) s := by
    have hD := ((hStep' (P / s)).comp s (hRecip s hs.ne')).mul hRecip'
    exact hD.congr_of_eventuallyEq (hNear.mono fun u hu => (hR u hu.ne').deriv)
  have hβ (u : ℝ) (hu : u ≠ 0) : HasDerivAt (beta j a) (deriv L u * R u + L u * deriv R u) u := by
    rw [(hL u).deriv, (hR u hu).deriv]
    exact (hL u).mul (hR u hu)
  have hβ' :=
    ((hL'.mul (hR s hs.ne')).add ((hL s).mul hR')).congr_of_eventuallyEq
      (hNear.mono fun u hu => (hβ u hu.ne').deriv)
  dsimp only
  constructor
  · rw [(hβ s hs.ne').deriv, (hL s).deriv, (hR s hs.ne').deriv]
    dsimp [L, R, P]
    field_simp
    ring
  · rw [hβ'.deriv, (hL s).deriv, (hR s hs.ne').deriv]
    dsimp [L, R, P]
    field_simp
    ring

/-- One constant bounds both weighted derivatives on the positive
occupation axis, uniformly in the base and exponent. -/
theorem orbit_calibration_beta_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j a : ℕ, ∀ s > (0 : ℝ),
      s * |deriv (beta j a) s| ≤ C ∧ s^2 * |deriv (deriv (beta j a)) s| ≤ C := by
  obtain ⟨K, hK, hStep⟩ := weighted_step_deriv_bounds
  refine ⟨4*K + 2*K^2, by positivity, fun j a s hs => ?_⟩
  let x := (j : ℝ)^a * s
  let y := (j : ℝ)^a / s
  let A₁ := x * deriv step x
  let B₁ := y * deriv step y
  let A₂ := x^2 * deriv (deriv step) x
  let B₂ := y^2 * deriv (deriv step) y
  have hFirst : s * deriv (beta j a) s = A₁ * step y - step x * B₁ :=
    (beta_scaled_derivs j a hs).1
  have hSecond : s^2 * deriv (deriv (beta j a)) s =
      A₂ * step y - 2 * A₁ * B₁ + step x * (B₂ + 2 * B₁) :=
    (beta_scaled_derivs j a hs).2
  have hA₁ : |A₁| ≤ K := (hStep x).1
  have hA₂ : |A₂| ≤ K := (hStep x).2
  have hB₁ : |B₁| ≤ K := (hStep y).1
  have hB₂ : |B₂| ≤ K := (hStep y).2
  have hLeft {v : ℝ} (hv : |v| ≤ K) : |v * step y| ≤ K := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (step_abs_le_one _)).trans hv
  have hRight {v D : ℝ} (hv : |v| ≤ D) : |step x * v| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (step_abs_le_one _)).trans hv
  have hMixed : |2 * A₁ * B₁| ≤ 2 * K^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), pow_two, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA₁ (by norm_num)) hB₁ (abs_nonneg _) (by positivity)
  have hRight₂ : |step x * (B₂ + 2 * B₁)| ≤ K + 2*K := by
    apply hRight
    refine (abs_add_le _ _).trans (add_le_add hB₂ ?_)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hB₁ (by norm_num)
  constructor
  · calc
      s * |deriv (beta j a) s| = |s * deriv (beta j a) s| := by
        rw [abs_mul, abs_of_nonneg hs.le]
      _ = |A₁ * step y - step x * B₁| := by rw [hFirst]
      _ ≤ K + K := (abs_sub _ _).trans (add_le_add (hLeft hA₁) (hRight hB₁))
      _ ≤ 4*K + 2*K^2 := by nlinarith [sq_nonneg K]
  · calc
      s^2 * |deriv (deriv (beta j a)) s| = |s^2 * deriv (deriv (beta j a)) s| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      _ = |A₂ * step y - 2 * A₁ * B₁ + step x * (B₂ + 2 * B₁)| := by rw [hSecond]
      _ ≤ (K + 2*K^2) + (K + 2*K) :=
        (abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hLeft hA₂) hMixed)) hRight₂)
      _ = 4*K + 2*K^2 := by ring

end QG.Scalar.Dynamics.Einstein
