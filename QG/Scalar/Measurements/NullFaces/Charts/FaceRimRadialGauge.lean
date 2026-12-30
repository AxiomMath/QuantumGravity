import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Rim-anchored inhomogeneous radial gauge in the literal face radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Laboratory

open private abs_add_le_of_bounds abs_sub_le_of_bounds abs_mul_le_of_bounds
  from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet

set_option autoImplicit false

/-- The regular (rr) forcing of the transverse displacement. -/
def faceRimAlphaSource (k hrr : ℝ → ℝ) (r : ℝ) : ℝ := hrr r / (2 * k r)

/-- The solution with zero transverse coefficient at the anchor. -/
def faceRimAlpha (R : ℝ) (k hrr : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in R..r, faceRimAlphaSource k hrr t

/-- The unscaled forcing of the angular displacement after solving the
transverse equation. The mixed coefficient uses the angular coordinate basis. -/
def faceRimAngularSource (R : ℝ) (k hrr hrA : ℝ → ℝ) (r : ℝ) : ℝ :=
  k r * faceRimAlpha R k hrr r - hrA r

/-- The angular displacement coefficient with zero value at the anchor. -/
def faceRimAngular (R : ℝ) (k hrr hrA : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in R..r, faceRimAngularSource R k hrr hrA t / t^2

/-- The radial displacement from the normalized sphere trace `τ`.
Here `a` is the unit-sphere eigenvalue of the fixed harmonic. -/
def faceRimRadial (a R : ℝ) (k hrr hrA τ : ℝ → ℝ) (r : ℝ) : ℝ :=
  a / 2 * (r * faceRimAngular R k hrr hrA r) - r * τ r / 4

private theorem faceRim_continuousOn_primitive {f : ℝ → ℝ} {R : ℝ}
    (hf : ContinuousOn f (Ioc 0 R)) :
    ContinuousOn (fun r => ∫ t in R..r, f t) (Ioc 0 R) := by
  intro r hr
  have hra : r/2 < r := by linarith [hr.1]
  have haR : r/2 ≤ R := hra.le.trans hr.2
  have hsub : Icc (r/2) R ⊆ Ioc 0 R := fun t ht =>
    ⟨(half_pos hr.1).trans_le ht.1, ht.2⟩
  have hInt := (hf.mono hsub).intervalIntegrable_of_Icc (μ := volume) haR
  have hC := intervalIntegral.continuousOn_primitive_interval' hInt (a := R) right_mem_uIcc
  rw [uIcc_of_le haR] at hC
  have hNear : Icc (r/2) R ∈ 𝓝[Ioc 0 R] r := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hra), self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht.le, ht'.2⟩
  exact (hC r ⟨hra.le, hr.2⟩).mono_of_mem_nhdsWithin hNear

private theorem faceRim_hasDerivAt_primitive {f : ℝ → ℝ} {R r : ℝ}
    (hf : ContinuousOn f (Ioc 0 R)) (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun s => ∫ t in R..s, f t) (f r) r := by
  have hsub : Icc r R ⊆ Ioc 0 R := fun _ ht => ⟨hr.1.trans_le ht.1, ht.2⟩
  have hd := (hf r ⟨hr.1, hr.2.le⟩).continuousAt (Ioc_mem_nhds hr.1 hr.2)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono hsub).intervalIntegrable_of_Icc hr.2.le).symm
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Ioc_self) r hr) hd

private theorem faceRim_alpha_continuousOn {k hrr : ℝ → ℝ} {R : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hn : ∀ r ∈ Ioc 0 R, k r ≠ 0) : ContinuousOn (faceRimAlpha R k hrr) (Ioc 0 R) :=
  faceRim_continuousOn_primitive (hh.div (continuousOn_const.mul hk)
    (fun r hr => mul_ne_zero (by norm_num) (hn r hr)))

private theorem faceRim_angular_integrand_continuousOn {k hrr hrA : ℝ → ℝ} {R : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ r ∈ Ioc 0 R, k r ≠ 0) :
    ContinuousOn (fun t => faceRimAngularSource R k hrr hrA t / t^2) (Ioc 0 R) :=
  ((hk.mul (faceRim_alpha_continuousOn hk hh hn)).sub hA).div
    (continuousOn_id.pow 2) (fun _ hr => pow_ne_zero _ hr.1.ne')

/-- The two integrals solve the actual inhomogeneous radial equations.
The normalized trace has equation `4 β + r τ - 2 a r y = 0`. -/
theorem faceRimRadialGauge_satisfies {k hrr hrA τ : ℝ → ℝ} {a R r : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ r ∈ Ioc 0 R, k r ≠ 0)
    (hr : r ∈ Ioo 0 R) :
    HasDerivAt (faceRimAlpha R k hrr) (faceRimAlphaSource k hrr r) r ∧
    HasDerivAt (faceRimAngular R k hrr hrA) (faceRimAngularSource R k hrr hrA r / r^2) r ∧
    4 * faceRimRadial a R k hrr hrA τ r + r * τ r - 2 * a * (r * faceRimAngular R k hrr hrA r) = 0 := by
  refine ⟨faceRim_hasDerivAt_primitive (hh.div (continuousOn_const.mul hk)
    (fun s hs => mul_ne_zero (by norm_num) (hn s hs))) hr,
    faceRim_hasDerivAt_primitive (faceRim_angular_integrand_continuousOn hk hh hA hn) hr, ?_⟩
  unfold faceRimRadial
  ring

private theorem faceRim_abs_integral_le {f : ℝ → ℝ} {r R P : ℝ}
    (hr : r ≤ R) (hf : ContinuousOn f (Icc r R)) (hP : ∀ t ∈ Icc r R, |f t| ≤ P) :
    |∫ t in R..r, f t| ≤ P * (R - r) := by
  rw [intervalIntegral.integral_symm, abs_neg]
  calc
    _ ≤ ∫ t in r..R, |f t| := intervalIntegral.abs_integral_le_integral_abs hr
    _ ≤ ∫ _ in r..R, P := intervalIntegral.integral_mono_on hr
      (hf.intervalIntegrable_of_Icc hr).abs intervalIntegrable_const hP
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem faceRim_integral_inv_sq {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ t in r..R, 1 / t^2) = 1/r - 1/R := by
  have hz : (0 : ℝ) ∉ uIcc r R := by rw [uIcc_of_le hrR]; exact fun h => hr.not_ge h.1
  have h := integral_zpow (a := r) (b := R) (n := -2) (Or.inr ⟨by norm_num, hz⟩)
  norm_num [zpow_neg, one_div] at h ⊢
  simpa only [div_neg, div_one, neg_sub] using h

private theorem faceRim_abs_weighted_integral_le {f : ℝ → ℝ} {r R F : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hf : ContinuousOn (fun t => f t / t^2) (Icc r R))
    (hF : ∀ t ∈ Icc r R, |f t| ≤ F) :
    |∫ t in R..r, f t / t^2| ≤ F * (1/r - 1/R) := by
  rw [intervalIntegral.integral_symm, abs_neg]
  have hInt : IntervalIntegrable (fun t => F * (1 / t^2)) volume r R :=
    (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (hr.trans_le ht.1).ne'))).intervalIntegrable_of_Icc hrR
  calc
    _ ≤ ∫ t in r..R, |f t / t^2| := intervalIntegral.abs_integral_le_integral_abs hrR
    _ ≤ ∫ t in r..R, F * (1 / t^2) := by
      apply intervalIntegral.integral_mono_on hrR (hf.intervalIntegrable_of_Icc hrR).abs hInt
      intro t ht
      rw [abs_div, abs_of_nonneg (sq_nonneg t), mul_one_div]
      exact div_le_div_of_nonneg_right (hF t ht) (sq_nonneg t)
    _ = _ := by rw [intervalIntegral.integral_const_mul, faceRim_integral_inv_sq hr hrR]

/-- Literal radius prices obtained from the anchored integrals. The bounds
apply uniformly if the same input constants work for each transported ray.
The factor (1-r/R) retains the angular anchoring at the rim. -/
theorem faceRimRadialGauge_values {k hrr hrA : ℝ → ℝ} {R P K H r : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hP : ∀ t ∈ Ioc 0 R, |faceRimAlphaSource k hrr t| ≤ P)
    (hK : ∀ t ∈ Ioc 0 R, |k t| ≤ K) (hH : ∀ t ∈ Ioc 0 R, |hrA t| ≤ H)
    (hr : r ∈ Ioc 0 R) :
    let F := K * (P * R) + H
    |faceRimAlpha R k hrr r| ≤ P * (R - r) ∧
    |faceRimAngularSource R k hrr hrA r| ≤ F ∧
    |faceRimAngular R k hrr hrA r| ≤ F * (1/r - 1/R) ∧
    |r * faceRimAngular R k hrr hrA r| ≤ F * (1 - r/R) := by
  intro F
  have hAlpha (t : ℝ) (ht : t ∈ Ioc 0 R) :
      |faceRimAlpha R k hrr t| ≤ P * (R - t) := by
    have hsub : Icc t R ⊆ Ioc 0 R := fun _ hz => ⟨ht.1.trans_le hz.1, hz.2⟩
    exact faceRim_abs_integral_le ht.2
      ((hh.div (continuousOn_const.mul hk)
        (fun u hu => mul_ne_zero (by norm_num) (hn u hu))).mono hsub)
      (fun u hu => hP u (hsub hu))
  have hP₀ : 0 ≤ P := (abs_nonneg _).trans (hP r hr)
  have hSource (t : ℝ) (ht : t ∈ Ioc 0 R) :
      |faceRimAngularSource R k hrr hrA t| ≤ F := by
    exact abs_sub_le_of_bounds (abs_mul_le_of_bounds (hK t ht)
      ((hAlpha t ht).trans (mul_le_mul_of_nonneg_left (sub_le_self _ ht.1.le) hP₀))) (hH t ht)
  have hsub : Icc r R ⊆ Ioc 0 R := fun _ hz => ⟨hr.1.trans_le hz.1, hz.2⟩
  have hy := faceRim_abs_weighted_integral_le hr.1 hr.2
    ((faceRim_angular_integrand_continuousOn hk hh hA hn).mono hsub)
    (fun t ht => hSource t (hsub ht))
  refine ⟨hAlpha r hr, hSource r hr, hy, ?_⟩
  rw [abs_mul, abs_of_pos hr.1]
  exact (mul_le_mul_of_nonneg_left hy hr.1.le).trans_eq (by
    have hR : 0 < R := hr.1.trans_le hr.2
    field_simp [hr.1.ne', hR.ne'])

/-- The first jet of (r y) has size (2F/r), directly from the derivative
of the anchored angular integral and the bound on that same integral. -/
theorem faceRimRadialGauge_first {k hrr hrA : ℝ → ℝ} {R P K H r : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hP : ∀ t ∈ Ioc 0 R, |faceRimAlphaSource k hrr t| ≤ P)
    (hK : ∀ t ∈ Ioc 0 R, |k t| ≤ K) (hH : ∀ t ∈ Ioc 0 R, |hrA t| ≤ H)
    (hr : r ∈ Ioo 0 R) :
    let F := K * (P * R) + H
    |deriv (faceRimAlpha R k hrr) r| ≤ P ∧
    |deriv (faceRimAngular R k hrr hrA) r| ≤ F/r^2 ∧
    |deriv (fun t => t * faceRimAngular R k hrr hrA t) r| ≤ 2 * F/r := by
  intro F
  have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
  obtain ⟨hα, hy, _⟩ := faceRimRadialGauge_satisfies (τ := 0) (a := 0) hk hh hA hn hr
  obtain ⟨_, hSource, hVal, _⟩ := faceRimRadialGauge_values hk hh hA hn hP hK hH hr'
  have hF₀ : 0 ≤ F := (abs_nonneg _).trans hSource
  have hDy : |faceRimAngularSource R k hrr hrA r / r^2| ≤ F/r^2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right hSource (sq_nonneg r)
  refine ⟨by rw [hα.deriv]; exact hP r hr', by rw [hy.deriv]; exact hDy, ?_⟩
  have hD : deriv (fun t => t * faceRimAngular R k hrr hrA t) r =
      1 * faceRimAngular R k hrr hrA r +
        r * (faceRimAngularSource R k hrr hrA r / r^2) := ((hasDerivAt_id' r).mul hy).deriv
  rw [hD, one_mul]
  calc
    _ ≤ F * (1/r - 1/R) + r * (F/r^2) :=
      abs_add_le_of_bounds hVal (abs_mul_le_of_bounds (le_of_eq (abs_of_pos hr.1)) hDy)
    _ ≤ F * (1/r) + r * (F/r^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_nonneg.mpr (hr.1.trans hr.2).le)) hF₀) le_rfl
    _ = _ := by field_simp [hr.1.ne']; ring

private theorem faceRim_weighted_angular_derivative {R r : ℝ} {k hrr hrA : ℝ → ℝ}
    (hr : 0 < r)
    (hy : HasDerivAt (faceRimAngular R k hrr hrA) (faceRimAngularSource R k hrr hrA r / r^2) r) :
    HasDerivAt (fun t => t * faceRimAngular R k hrr hrA t)
      (faceRimAngular R k hrr hrA r + faceRimAngularSource R k hrr hrA r / r) r := by
  convert (hasDerivAt_id' r).mul hy using 1
  simp only [one_mul]
  field_simp [hr.ne']

private theorem faceRim_weighted_angular_second {k hrr hrA : ℝ → ℝ} {R r FA : ℝ}
    (hr : r ∈ Ioo 0 R)
    (hyAt : ∀ t ∈ Ioo 0 R, HasDerivAt (faceRimAngular R k hrr hrA)
      (faceRimAngularSource R k hrr hrA t / t^2) t)
    (hF : HasDerivAt (faceRimAngularSource R k hrr hrA) FA r) :
    HasDerivAt (deriv (fun t => t * faceRimAngular R k hrr hrA t)) (FA/r) r := by
  have hyg : deriv (fun t => t * faceRimAngular R k hrr hrA t) =ᶠ[𝓝 r]
      fun t => faceRimAngular R k hrr hrA t + faceRimAngularSource R k hrr hrA t / t := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (faceRim_weighted_angular_derivative ht.1 (hyAt t ht)).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hyg
  convert (hyAt r hr).add (hF.div (hasDerivAt_id' r) hr.1.ne') using 1
  simp only [mul_one]
  field_simp [hr.1.ne']
  ring

/-- The weighted angular coefficient has second radial derivative exactly
the derivative of the unscaled forcing divided by the literal radius. -/
theorem faceRimRadialGauge_second {k hrr hrA : ℝ → ℝ} {R r PA FA : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hr : r ∈ Ioo 0 R)
    (hP : HasDerivAt (faceRimAlphaSource k hrr) PA r)
    (hF : HasDerivAt (faceRimAngularSource R k hrr hrA) FA r) :
    HasDerivAt (deriv (faceRimAlpha R k hrr)) PA r ∧
    HasDerivAt (deriv (fun t => t * faceRimAngular R k hrr hrA t)) (FA/r) r := by
  have hyAt (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    (faceRimRadialGauge_satisfies (τ := 0) (a := 0) hk hh hA hn ht).2.1
  have hαg : deriv (faceRimAlpha R k hrr) =ᶠ[𝓝 r] faceRimAlphaSource k hrr := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (faceRimRadialGauge_satisfies (τ := 0) (a := 0) hk hh hA hn ht).1.deriv
  exact ⟨hP.congr_of_eventuallyEq hαg, faceRim_weighted_angular_second hr hyAt hF⟩

/-- The unscaled angular forcing differentiates using the already solved
transverse equation, without any angular or transverse differentiations. -/
theorem faceRimAngularSource_hasDerivAt {k hrr hrA : ℝ → ℝ} {R r dk dhrA : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hr : r ∈ Ioo 0 R) (hk' : HasDerivAt k dk r) (hA' : HasDerivAt hrA dhrA r) :
    HasDerivAt (faceRimAngularSource R k hrr hrA)
      (dk * faceRimAlpha R k hrr r + k r * faceRimAlphaSource k hrr r - dhrA) r :=
  (hk'.mul (faceRimRadialGauge_satisfies (τ := 0) (a := 0) hk hh hA hn hr).1).sub hA'

private theorem faceRim_trace_derivative {k hrr hrA τ : ℝ → ℝ} {a R r : ℝ}
    (hY' : DifferentiableAt ℝ (fun t => t * faceRimAngular R k hrr hrA t) r)
    (hτ : DifferentiableAt ℝ τ r) :
    HasDerivAt (faceRimRadial a R k hrr hrA τ)
      (a/2 * deriv (fun t => t * faceRimAngular R k hrr hrA t) r -
        (τ r + r * deriv τ r)/4) r := by
  have hτp : HasDerivAt (fun t => t * τ t / 4) ((τ r + r * deriv τ r)/4) r := by
    simpa only [Pi.mul_apply, one_mul] using ((hasDerivAt_id' r).mul hτ.hasDerivAt).div_const 4
  exact (hY'.hasDerivAt.const_mul (a/2)).sub hτp

/-- The algebraic radius reset uses the normalized angular trace. These
first-jet estimates require its value and its radial derivative at the cut. -/
theorem faceRimRadialGauge_trace_prices {k hrr hrA τ : ℝ → ℝ} {a R r V D T0 T1 : ℝ}
    (hr : 0 < r)
    (hY : |r * faceRimAngular R k hrr hrA r| ≤ V)
    (hY' : DifferentiableAt ℝ (fun t => t * faceRimAngular R k hrr hrA t) r)
    (hD : |deriv (fun t => t * faceRimAngular R k hrr hrA t) r| ≤ D)
    (hτ : DifferentiableAt ℝ τ r) (hT : |τ r| ≤ T0) (hT' : |deriv τ r| ≤ T1) :
    |faceRimRadial a R k hrr hrA τ r| ≤ (|a|/2) * V + r * T0 / 4 ∧
      |deriv (faceRimRadial a R k hrr hrA τ) r| ≤ (|a|/2) * D + (T0 + r * T1)/4 := by
  have h2 : |a / 2| = |a| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h4 : |(4 : ℝ)| = 4 := by norm_num
  have hβ := faceRim_trace_derivative (a := a) hY' hτ
  constructor
  · unfold faceRimRadial
    apply abs_sub_le_of_bounds
    · simpa only [h2] using abs_mul_le_of_bounds (le_refl |a / 2|) hY
    · rw [abs_div, h4]
      exact div_le_div_of_nonneg_right
        (abs_mul_le_of_bounds (le_of_eq (abs_of_pos hr)) hT) (by norm_num)
  · rw [hβ.deriv]
    apply abs_sub_le_of_bounds
    · simpa only [h2] using abs_mul_le_of_bounds (le_refl |a / 2|) hD
    · rw [abs_div, h4]
      exact div_le_div_of_nonneg_right
        (abs_add_le_of_bounds hT (abs_mul_le_of_bounds (le_of_eq (abs_of_pos hr)) hT'))
        (by norm_num)

/-- The radial component has the second derivative forced by the weighted
angular jet and the normalized trace. In particular, if the first derivative
of the angular forcing is bounded by `F₁/r`, the angular contribution is
bounded by `|a| * F₁ / (2*r²)`. -/
theorem faceRimRadialGauge_trace_second {k hrr hrA τ : ℝ → ℝ} {a R r FA T2 : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hr : r ∈ Ioo 0 R) (hτ : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ τ t)
    (hF : HasDerivAt (faceRimAngularSource R k hrr hrA) FA r)
    (hT2 : HasDerivAt (deriv τ) T2 r) :
    HasDerivAt (deriv (faceRimRadial a R k hrr hrA τ))
      (a/2 * (FA/r) - (2 * deriv τ r + r * T2)/4) r := by
  let Y := fun t => t * faceRimAngular R k hrr hrA t
  have hY (t : ℝ) (ht : t ∈ Ioo 0 R) :=
    faceRim_weighted_angular_derivative ht.1
      (faceRimRadialGauge_satisfies (a := a) (τ := τ) hk hh hA hn ht).2.1
  have hSecond : HasDerivAt (deriv Y) (FA/r) r :=
    faceRim_weighted_angular_second hr
      (fun t ht => (faceRimRadialGauge_satisfies (a := a) (τ := τ) hk hh hA hn ht).2.1) hF
  have hτp : HasDerivAt (fun t => (τ t + t * deriv τ t) / 4)
      ((2 * deriv τ r + r * T2)/4) r := by
    have hs : HasDerivAt (fun t => τ t + t * deriv τ t)
        (deriv τ r + (1 * deriv τ r + r * T2)) r :=
      (hτ r hr).hasDerivAt.add ((hasDerivAt_id' r).mul hT2)
    convert hs.div_const 4 using 1
    ring
  have hGerm : deriv (faceRimRadial a R k hrr hrA τ) =ᶠ[𝓝 r]
      fun t => a/2 * deriv Y t - (τ t + t * deriv τ t)/4 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    exact (faceRim_trace_derivative ((hY t ht).differentiableAt) (hτ t ht)).deriv
  exact ((hSecond.const_mul (a/2)).sub hτp).congr_of_eventuallyEq hGerm

/-- A second radial jet price for each coefficient. The forcing slopes and
normalized trace slopes are pointwise at the cut on the same literal radius. -/
theorem faceRimRadialGauge_second_prices {k hrr hrA τ : ℝ → ℝ} {a R r PA FA T2 P2 F1 T1 T2B : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hr : r ∈ Ioo 0 R) (hτ : ∀ t ∈ Ioo 0 R, DifferentiableAt ℝ τ t)
    (hP : HasDerivAt (faceRimAlphaSource k hrr) PA r)
    (hF : HasDerivAt (faceRimAngularSource R k hrr hrA) FA r)
    (hT2 : HasDerivAt (deriv τ) T2 r)
    (hP2 : |PA| ≤ P2/r^2) (hF1 : |FA| ≤ F1/r)
    (hT1 : |deriv τ r| ≤ T1/r) (hT2B : |T2| ≤ T2B/r^2) :
    |deriv (deriv (faceRimAlpha R k hrr)) r| ≤ P2/r^2 ∧
    |deriv (deriv (fun t => t * faceRimAngular R k hrr hrA t)) r| ≤ F1/r^2 ∧
    |deriv (deriv (faceRimRadial a R k hrr hrA τ)) r| ≤
      (|a|/2) * (F1/r^2) + (2*T1 + T2B)/(4*r) := by
  obtain ⟨hα, hY⟩ := faceRimRadialGauge_second hk hh hA hn hr hP hF
  have hβ := faceRimRadialGauge_trace_second (a := a) hk hh hA hn hr hτ hF hT2
  have hAngular : |FA/r| ≤ F1/r^2 := by
    rw [abs_div, abs_of_pos hr.1, pow_two, ← div_div]
    exact div_le_div_of_nonneg_right hF1 hr.1.le
  rw [hα.deriv, hY.deriv, hβ.deriv]
  refine ⟨hP2, hAngular, ?_⟩
  have hProduct : |a/2 * (FA/r)| ≤ (|a|/2) * (F1/r^2) := by
    rw [abs_mul, abs_div a, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact mul_le_mul_of_nonneg_left hAngular (div_nonneg (abs_nonneg _) (by norm_num))
  have hTrace : |(2 * deriv τ r + r * T2)/4| ≤ (2*T1 + T2B)/(4*r) := by
    rw [abs_div, abs_of_nonneg (show 0 ≤ (4 : ℝ) by norm_num)]
    calc
      _ ≤ (2 * (T1/r) + r * (T2B/r^2))/4 := div_le_div_of_nonneg_right
        (abs_add_le_of_bounds
          (abs_mul_le_of_bounds (le_of_eq (by norm_num : |(2 : ℝ)| = 2)) hT1)
          (abs_mul_le_of_bounds (le_of_eq (abs_of_pos hr.1)) hT2B)) (by norm_num)
      _ = _ := by field_simp [hr.1.ne']
  exact abs_sub_le_of_bounds hProduct hTrace

/-- On every compact punctured band ending at the rim, the anchored
integrals are the unique continuous solution with the stated interior
derivatives. The trace fixes the radius reset once the angular solution
is fixed. -/
theorem faceRimRadialGauge_unique {k hrr hrA τ α y β : ℝ → ℝ} {a R r : ℝ}
    (hk : ContinuousOn k (Ioc 0 R)) (hh : ContinuousOn hrr (Ioc 0 R))
    (hA : ContinuousOn hrA (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, k t ≠ 0)
    (hαC : ContinuousOn α (Ioc 0 R)) (hyC : ContinuousOn y (Ioc 0 R))
    (hAnch : α R = 0 ∧ y R = 0) (hr : r ∈ Ioc 0 R)
    (hα : ∀ t ∈ Ioo 0 R, HasDerivAt α (faceRimAlphaSource k hrr t) t)
    (hy : ∀ t ∈ Ioo 0 R, HasDerivAt y ((k t * α t - hrA t)/t^2) t)
    (hβ : ∀ t ∈ Ioc 0 R, 4 * β t + t * τ t - 2 * a * (t * y t) = 0) :
    α r = faceRimAlpha R k hrr r ∧ y r = faceRimAngular R k hrr hrA r ∧
      β r = faceRimRadial a R k hrr hrA τ r := by
  have hSub (s : ℝ) (hs : s ∈ Ioc 0 R) : Icc s R ⊆ Ioc 0 R := fun t ht =>
    ⟨hs.1.trans_le ht.1, ht.2⟩
  have hαEq (s : ℝ) (hs : s ∈ Ioc 0 R) : α s = faceRimAlpha R k hrr s := by
    have hCont : ContinuousOn (faceRimAlphaSource k hrr) (Ioc 0 R) :=
      hh.div (continuousOn_const.mul hk) (fun t ht => mul_ne_zero (by norm_num) (hn t ht))
    have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (hαC.mono (hSub s hs))
      (fun t (ht : t ∈ Ioo s R) => hα t ⟨hs.1.trans ht.1, ht.2⟩)
      ((hCont.mono (hSub s hs)).intervalIntegrable_of_Icc hs.2)
    rw [faceRimAlpha, intervalIntegral.integral_symm, hEq, hAnch.1, zero_sub, neg_neg]
  have hD (t : ℝ) (ht : t ∈ Ioo r R) :
      HasDerivAt y (faceRimAngularSource R k hrr hrA t / t^2) t := by
    have ht' : t ∈ Ioo 0 R := ⟨hr.1.trans ht.1, ht.2⟩
    simpa only [faceRimAngularSource, ← hαEq t ⟨ht'.1, ht'.2.le⟩] using hy t ht'
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (hyC.mono (hSub r hr)) hD
    (((faceRim_angular_integrand_continuousOn hk hh hA hn).mono (hSub r hr)).intervalIntegrable_of_Icc hr.2)
  have hyEq : y r = faceRimAngular R k hrr hrA r := by
    rw [faceRimAngular, intervalIntegral.integral_symm, hEq, hAnch.2, zero_sub, neg_neg]
  refine ⟨hαEq r hr, hyEq, ?_⟩
  unfold faceRimRadial
  rw [← hyEq]
  linarith [hβ r hr]

/-- Zero forcing on the interval between the evaluation radius and the rim
gives a zero displacement there, including a collar across the rim. -/
theorem faceRimRadialGauge_zero_of_zero_interval {k hrr hrA τ : ℝ → ℝ} {a R r : ℝ}
    (hrr₀ : ∀ t ∈ uIcc R r, hrr t = 0) (hA₀ : ∀ t ∈ uIcc R r, hrA t = 0)
    (hτ : τ r = 0) :
    faceRimAlpha R k hrr r = 0 ∧ faceRimAngular R k hrr hrA r = 0 ∧
      faceRimRadial a R k hrr hrA τ r = 0 := by
  have hα (t : ℝ) (ht : t ∈ uIcc R r) : faceRimAlpha R k hrr t = 0 := by
    unfold faceRimAlpha
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => by
      rw [faceRimAlphaSource, hrr₀ s (uIcc_subset_uIcc_left ht hs), zero_div]
    ]
    simp
  have hy : faceRimAngular R k hrr hrA r = 0 := by
    unfold faceRimAngular
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => by
      rw [faceRimAngularSource, hα t ht, hA₀ t ht, mul_zero, sub_zero, zero_div]
    ]
    simp
  exact ⟨hα r right_mem_uIcc, hy, by simp [faceRimRadial, hy, hτ]⟩

end QG.Scalar.Laboratory
