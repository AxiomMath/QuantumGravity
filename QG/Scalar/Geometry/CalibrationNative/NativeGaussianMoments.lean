import QG.Scalar.Geometry.CalibrationNative.NativeGaussianComparison

/-! The actual middle anti-Wick Gaussian has mass one, zero mean, and
second norm moment equal to the complex mesh dimension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace QG.Scalar.Geometry.NativeGaussianMoments
open ScalarModel NativeAntiWickCoherent NativeGaussianComparison

variable (P : DS.Modes)

def profile (b : ℝ) (ξ : MeshSpace P) : ℝ :=
  Real.exp (-b * ‖ξ‖ ^ 2)

private theorem integral_profile {b : ℝ} (hb : 0 < b) :
    (∫ ξ : MeshSpace P, profile P b ξ) = (Real.pi / b) ^ P.d := by
  have hDim : Module.finrank ℝ (MeshSpace P) = 2 * P.d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (MeshSpace P), Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := MeshSpace P) hb
  rw [hDim] at he
  push_cast at he
  rw [show (2 * (P.d : ℝ) / 2) = (P.d : ℝ) by ring, Real.rpow_natCast] at he
  exact he

private theorem integrable_profile {b : ℝ} (hb : 0 < b) :
    Integrable (profile P b) (volume : Measure (MeshSpace P)) := by
  by_contra h
  have he := integral_profile P hb
  rw [integral_undef h] at he
  exact (pow_pos (div_pos Real.pi_pos hb) _).ne' he.symm

/-- The second norm moment computed by differentiating the
unnormalized Gaussian mass in its inverse variance. -/
theorem integral_sq_profile :
    Integrable (fun ξ : MeshSpace P => ‖ξ‖ ^ 2 * profile P 1 ξ) ∧
      (∫ ξ : MeshSpace P, ‖ξ‖ ^ 2 * profile P 1 ξ) = P.d * Real.pi ^ P.d := by
  let F := profile P
  let G (b : ℝ) (ξ : MeshSpace P) := -(‖ξ‖ ^ 2) * F b ξ
  have hg (b : ℝ) (ξ : MeshSpace P) : HasDerivAt (fun t => F t ξ) (G b ξ) b := by
    have hh := (((hasDerivAt_id b).neg).mul_const (‖ξ‖ ^ 2)).exp
    simpa [F, G, profile, mul_comm] using hh
  have hCont (b : ℝ) : Continuous (F b) := by unfold F profile; fun_prop
  have hGc : Continuous (G 1) := (continuous_norm.pow 2).neg.mul (hCont 1)
  have hbnd : ∀ ξ : MeshSpace P, ∀ b ∈ Ioi (1 / 2 : ℝ), ‖G b ξ‖ ≤ 4 * F (1 / 4) ξ := by
    intro ξ b hb
    let t := ‖ξ‖ ^ 2
    have ht : 0 ≤ t := sq_nonneg _
    have hE : t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have hE' : t ≤ 4 * Real.exp (t / 4) := by linarith
    have hExp : Real.exp (-b * t) ≤ Real.exp (-(1 / 2) * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb.le) ht)
    change ‖-t * Real.exp (-b * t)‖ ≤ 4 * Real.exp (-(1 / 4) * t)
    rw [norm_mul, norm_neg, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ (4 * Real.exp (t / 4)) * Real.exp (-(1 / 2) * t) :=
        mul_le_mul hE' hExp (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (MeshSpace P))) (s := Ioi (1 / 2 : ℝ)) (x₀ := (1 : ℝ))
    (Ioi_mem_nhds (by norm_num)) (Eventually.of_forall fun b => (hCont b).aestronglyMeasurable)
    (integrable_profile P one_pos) hGc.aestronglyMeasurable (Eventually.of_forall hbnd)
    ((integrable_profile P (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 4)
    (Eventually.of_forall fun ξ b _ => hg b ξ)
  have hPow := ((hasDerivAt_const (1 : ℝ) Real.pi).div (hasDerivAt_id (1 : ℝ)) one_ne_zero).pow P.d
  have hEq : (fun b => ∫ ξ : MeshSpace P, F b ξ) =ᶠ[𝓝 (1 : ℝ)]
      (fun b => (Real.pi / b) ^ P.d) := (show ∀ᶠ b : ℝ in 𝓝 1, b ∈ Ioi 0 from Ioi_mem_nhds zero_lt_one).mono
    (fun _ hb => integral_profile P hb)
  have hDerivative := (hDiff.2.congr_of_eventuallyEq hEq.symm).unique hPow
  have hNeg (ξ : MeshSpace P) : G 1 ξ = -(‖ξ‖ ^ 2 * F 1 ξ) := by simp [G, neg_mul]
  simp_rw [hNeg, integral_neg] at hDerivative
  simp only [Pi.div_apply, one_pow, div_one, id_eq, zero_sub, mul_one] at hDerivative
  have hm : Real.pi ^ (P.d - 1) * Real.pi * P.d = P.d * Real.pi ^ P.d := by
    cases h : P.d with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      ring
  constructor
  · exact hDiff.1.neg.congr (Eventually.of_forall fun ξ => by
      change -(G 1 ξ) = _
      rw [hNeg, neg_neg])
  · change (∫ ξ : MeshSpace P, ‖ξ‖ ^ 2 * F 1 ξ) = _
    linear_combination -hDerivative + hm

def density (ξ : MeshSpace P) : ℝ≥0 :=
  ⟨profile P 1 ξ / Real.pi ^ P.d, div_nonneg (Real.exp_pos _).le (pow_nonneg Real.pi_pos.le _)⟩

def gaussian : Measure (MeshSpace P) := volume.withDensity fun ξ => (density P ξ : ℝ≥0∞)

private theorem density_measurable : Measurable (density P) := by
  have h : Measurable (fun ξ : MeshSpace P => profile P 1 ξ / Real.pi ^ P.d) := by
    unfold profile
    fun_prop
  exact h.subtype_mk

instance gaussian_probability : IsProbabilityMeasure (gaussian P) := by
  constructor
  rw [gaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hh : (fun ξ => (density P ξ : ℝ≥0∞)) =
      fun ξ => ENNReal.ofReal (profile P 1 ξ / Real.pi ^ P.d) := by
    funext ξ
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hh, ← ofReal_integral_eq_lintegral_ofReal ((integrable_profile P one_pos).div_const _)
    (Eventually.of_forall fun ξ => (density P ξ).2), integral_div, integral_profile P one_pos,
    div_one, div_self (pow_ne_zero _ Real.pi_ne_zero), ENNReal.ofReal_one]

private theorem gaussian_integrable_sq : Integrable (fun ξ : MeshSpace P => ‖ξ‖ ^ 2) (gaussian P) := by
  rw [gaussian, integrable_withDensity_iff_integrable_coe_smul (density_measurable P)]
  change Integrable (fun ξ : MeshSpace P => profile P 1 ξ / Real.pi ^ P.d * ‖ξ‖ ^ 2) _
  simpa only [div_mul_eq_mul_div, mul_comm (profile P 1 _)] using (integral_sq_profile P).1.div_const
    (Real.pi ^ P.d)

theorem gaussian_integrable_norm : Integrable (fun ξ : MeshSpace P => ‖ξ‖) (gaussian P) := by
  apply ((integrable_const 1).add (gaussian_integrable_sq P)).mono' continuous_norm.aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by simpa using (show ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 from by nlinarith [sq_nonneg (‖ξ‖ - 1)])

theorem gaussian_mean : (∫ ξ : MeshSpace P, ξ ∂gaussian P) = 0 := by
  rw [gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
  let g (ξ : MeshSpace P) := (density P ξ : ℝ) • ξ
  have hOdd : (fun ξ => g (-ξ)) = fun ξ => -g ξ := by funext ξ; simp [g, density, profile, smul_neg]
  have h := integral_neg_eq_self g volume
  rw [hOdd, integral_neg] at h
  change (∫ ξ, g ξ) = 0
  have hTwo : (2 : ℝ) • (∫ ξ, g ξ) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp hTwo).resolve_left (by norm_num)

theorem gaussian_secondMoment : (∫ ξ : MeshSpace P, ‖ξ‖ ^ 2 ∂gaussian P) = P.d := by
  rw [gaussian, integral_withDensity_eq_integral_smul (density_measurable P)]
  change (∫ ξ : MeshSpace P, profile P 1 ξ / Real.pi ^ P.d * ‖ξ‖ ^ 2) = _
  simp_rw [div_mul_eq_mul_div, mul_comm (profile P 1 _), integral_div, (integral_sq_profile P).2,
    mul_div_cancel_right₀ _ (pow_ne_zero _ Real.pi_ne_zero)]

end QG.Scalar.Geometry.NativeGaussianMoments
