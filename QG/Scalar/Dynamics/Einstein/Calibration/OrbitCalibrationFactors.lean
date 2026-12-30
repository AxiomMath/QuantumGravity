import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBeta

/-! Smooth band and global factors of the squared calibration normalizer. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open Scattering (step_zero)
open Scattering.ParticleCalibration (beta normalizer)
open private beta_bounds from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false

def orbitBandFactor (j : ℕ) (s : ℝ) : ℝ := (s⁻¹ * beta j 128 s)^2

def orbitGlobalFactor (j : ℕ) (s : ℝ) : ℝ := (beta j 32 s)^2

theorem orbit_calibration_factors_eq (j : ℕ) (s t : ℝ) :
    orbitBandFactor j s * orbitGlobalFactor j t = (normalizer j s t)^2 := by
  simp only [orbitBandFactor, orbitGlobalFactor, normalizer, mul_pow]

theorem orbit_band_factor_smooth (j : ℕ) : ContDiff ℝ ∞ (orbitBandFactor j) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s = 0
  · subst s
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hCont : ContinuousAt (fun t : ℝ => (j : ℝ)^128 * t) 0 :=
      continuousAt_const.mul continuousAt_id
    have hlt : (j : ℝ)^128 * (0 : ℝ) < 1 := by simp
    filter_upwards [hCont.eventually (eventually_lt_nhds hlt)] with t ht
    simp [orbitBandFactor, beta, step_zero _ ht.le]
  · exact ((contDiffAt_id.inv hs).mul (orbit_calibration_beta_smooth j 128).contDiffAt).pow 2

theorem orbit_global_factor_smooth (j : ℕ) : ContDiff ℝ ∞ (orbitGlobalFactor j) :=
  (orbit_calibration_beta_smooth j 32).pow 2

private theorem square_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun t => f t ^ 2) s = 2 * f s * deriv f s ∧
      deriv (deriv (fun t => f t ^ 2)) s = 2 * deriv f s ^ 2 + 2 * f s * deriv (deriv f) s := by
  have h₁ (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by simp) t).hasDerivAt
  have h₂ : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) s).hasDerivAt
  have hd (t : ℝ) : HasDerivAt (fun u => f u ^ 2) (2 * f t * deriv f t) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (h₁ t).fun_pow 2
  have hdd := (((h₁ s).const_mul 2).mul h₂).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hd t).deriv)
  refine ⟨(hd s).deriv, ?_⟩
  rw [hdd.deriv]
  ring

private theorem scaled_beta_square_bounds :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j a : ℕ, ∀ s > (0 : ℝ),
      |(beta j a s)^2| ≤ 1 ∧
        |s * deriv (fun t => (beta j a t)^2) s| ≤ D ∧
        |s^2 * deriv (deriv (fun t => (beta j a t)^2)) s| ≤ D := by
  obtain ⟨K, hK, hBeta⟩ := orbit_calibration_beta_derivative_bounds
  refine ⟨2*K^2 + 2*K, by positivity, fun j a s hs => ?_⟩
  let f := beta j a
  obtain ⟨h₁, h₂⟩ := square_derivs (orbit_calibration_beta_smooth j a) s
  have hVal : |f s| ≤ 1 := by
    rw [abs_of_nonneg (beta_bounds j a s).1]
    exact (beta_bounds j a s).2
  have hFirst : |s * deriv f s| ≤ K := by
    rw [abs_mul, abs_of_nonneg hs.le]
    exact (hBeta j a s hs).1
  have hSecond : |s^2 * deriv (deriv f) s| ≤ K := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
    exact (hBeta j a s hs).2
  change |f s ^ 2| ≤ 1 ∧ |s * deriv (fun t => f t ^ 2) s| ≤ 2*K^2 + 2*K ∧
    |s^2 * deriv (deriv (fun t => f t ^ 2)) s| ≤ 2*K^2 + 2*K
  have hMixed {z : ℝ} (hz : |z| ≤ K) : |2 * f s * z| ≤ 2*K := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ 2 * 1 * K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hVal (by norm_num)) hz (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hVal
  · rw [h₁, show s * (2 * f s * deriv f s) = 2 * f s * (s * deriv f s) by ring]
    exact (hMixed hFirst).trans (by nlinarith [sq_nonneg K])
  · rw [h₂, show s^2 * (2 * deriv f s ^ 2 + 2 * f s * deriv (deriv f) s) =
        2 * (s * deriv f s)^2 + 2 * f s * (s^2 * deriv (deriv f) s) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hMixed hSecond))
    rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hFirst 2) (by norm_num)

private theorem band_factor_scaled_derivs (j : ℕ) {s : ℝ} (hs : 0 < s) :
    let G (t : ℝ) := (beta j 128 t)^2
    s^2 * orbitBandFactor j s = G s ∧
    s^3 * deriv (orbitBandFactor j) s = -2 * G s + s * deriv G s ∧
    s^4 * deriv (deriv (orbitBandFactor j)) s =
      6 * G s - 4 * (s * deriv G s) + s^2 * deriv (deriv G) s := by
  let G (t : ℝ) := (beta j 128 t)^2
  let I (t : ℝ) := 1 / t^2
  have hEq : orbitBandFactor j = fun t => I t * G t := by
    funext t
    simp [orbitBandFactor, I, G, mul_pow, inv_pow]
  have hNear : ∀ᶠ t in 𝓝 s, 0 < t := Ioi_mem_nhds hs
  have hI (t : ℝ) (ht : t ≠ 0) : HasDerivAt I (-2 / t^3) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div ((hasDerivAt_id t).fun_pow 2)
      (pow_ne_zero 2 ht)).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_sub, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [ht]
  have hI' : HasDerivAt (deriv I) (6 / s^4) s := by
    refine (((hasDerivAt_const s (-2 : ℝ)).fun_div ((hasDerivAt_id s).fun_pow 3)
      (pow_ne_zero 3 hs.ne')).congr_deriv ?_).congr_of_eventuallyEq
        (hNear.mono fun t ht => (hI t ht.ne').deriv)
    simp only [id_eq, zero_mul, zero_sub, Nat.cast_ofNat, Nat.reduceSub, mul_one]
    field_simp [hs.ne']
    ring
  have hSmooth : ContDiff ℝ ∞ G := (orbit_calibration_beta_smooth j 128).pow 2
  have hG (t : ℝ) : HasDerivAt G (deriv G t) t :=
    (hSmooth.differentiable (by simp) t).hasDerivAt
  have hG' : HasDerivAt (deriv G) (deriv (deriv G) s) s :=
    ((contDiff_infty_iff_deriv.mp hSmooth).2.differentiable (by simp) s).hasDerivAt
  have hd (t : ℝ) (ht : t ≠ 0) :
      HasDerivAt (orbitBandFactor j) (deriv I t * G t + I t * deriv G t) t := by
    rw [hEq, (hI t ht).deriv]
    exact (hI t ht).mul (hG t)
  have hdd := ((hI'.mul (hG s)).add ((hI s hs.ne').mul hG')).congr_of_eventuallyEq
    (hNear.mono fun t ht => (hd t ht.ne').deriv)
  change s^2 * orbitBandFactor j s = G s ∧
    s^3 * deriv (orbitBandFactor j) s = -2 * G s + s * deriv G s ∧
    s^4 * deriv (deriv (orbitBandFactor j)) s =
      6 * G s - 4 * (s * deriv G s) + s^2 * deriv (deriv G) s
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]
    dsimp [I]
    field_simp [hs.ne']
  · rw [(hd s hs.ne').deriv, (hI s hs.ne').deriv]
    dsimp [I]
    field_simp [hs.ne']
  · rw [hdd.deriv, (hI s hs.ne').deriv]
    dsimp [I]
    field_simp [hs.ne']
    ring

/-- A common constant controls both squared normalizer factors and their
first two derivatives at the indicated powers of the positive occupation. -/
theorem orbit_calibration_factors_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ s > (0 : ℝ),
      s^2 * |orbitBandFactor j s| ≤ C ∧
      s^3 * |deriv (orbitBandFactor j) s| ≤ C ∧
      s^4 * |deriv (deriv (orbitBandFactor j)) s| ≤ C ∧
      |orbitGlobalFactor j s| ≤ C ∧
      s * |deriv (orbitGlobalFactor j) s| ≤ C ∧
      s^2 * |deriv (deriv (orbitGlobalFactor j)) s| ≤ C := by
  obtain ⟨D, hD, hBeta⟩ := scaled_beta_square_bounds
  refine ⟨6 + 5*D, by positivity, fun j s hs => ?_⟩
  let G (t : ℝ) := (beta j 128 t)^2
  have h₀ : |G s| ≤ 1 := (hBeta j 128 s hs).1
  have h₁ : |s * deriv G s| ≤ D := (hBeta j 128 s hs).2.1
  have h₂ : |s^2 * deriv (deriv G) s| ≤ D := (hBeta j 128 s hs).2.2
  obtain ⟨hb₀, hb₁, hb₂⟩ := band_factor_scaled_derivs j hs
  obtain ⟨hg₀, hg₁, hg₂⟩ := hBeta j 32 s hs
  have hConst {v k : ℝ} (hk : 0 ≤ k) : |k * v| = k * |v| := by
    rw [abs_mul, abs_of_nonneg hk]
  have hOne : 1 ≤ 6 + 5*D := by linarith
  have hDle : D ≤ 6 + 5*D := by linarith
  refine ⟨?_, ?_, ?_, hg₀.trans hOne, ?_, ?_⟩
  · rw [← hConst (sq_nonneg s), hb₀]
    exact h₀.trans hOne
  · rw [← hConst (pow_nonneg hs.le 3), hb₁]
    refine ((abs_add_le _ _).trans (add_le_add ?_ h₁)).trans (by linarith : 2 + D ≤ 6 + 5*D)
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left h₀ (by norm_num)).trans_eq (by norm_num)
  · rw [← hConst (pow_nonneg hs.le 4), hb₂]
    refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) h₂)).trans
      (by linarith : (6 + 4*D) + D ≤ 6 + 5*D)
    · rw [hConst (by norm_num : (0 : ℝ) ≤ 6)]
      exact (mul_le_mul_of_nonneg_left h₀ (by norm_num)).trans_eq (by norm_num)
    · rw [hConst (by norm_num : (0 : ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  · rw [← hConst hs.le]
    exact hg₁.trans hDle
  · rw [← hConst (sq_nonneg s)]
    exact hg₂.trans hDle

end QG.Scalar.Dynamics.Einstein
