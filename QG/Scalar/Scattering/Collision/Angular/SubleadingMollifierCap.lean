import QG.Scalar.Scattering.Collision.Angular.SubleadingRowMean
import QG.Scalar.Scattering.Collision.Mixed.MixedRestChart
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The normalized antipodal cap tents approximate each continuous even test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Scattering
open ScalarModel

namespace SubleadingMollifier

private local instance : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def tent (n : ℕ) (r : ℝ) : ℝ :=
  max (width n - r) 0 + max (width n - (1-r)) 0

private theorem continuous_tent (n : ℕ) : Continuous (tent n) :=
  ((continuous_const.sub continuous_id).max continuous_const).add
    ((continuous_const.sub (continuous_const.sub continuous_id)).max continuous_const)

private theorem tent_nonneg (n : ℕ) (r : ℝ) : 0 ≤ tent n r :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

private def capMass (n : ℕ) : ℝ := (∫ r in (0 : ℝ)..1, tent n r) / (8 * Real.pi)

private theorem capMass_pos (n : ℕ) : 0 < capMass n := by
  unfold capMass
  apply div_pos _ (by positivity)
  have hzero : 0 < tent n 0 := by
    have hw : 0 < width n := by unfold width; positivity
    unfold tent
    linarith only [hw, le_max_left (width n - 0) 0, le_max_right (width n - (1-0)) 0]
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const (continuous_tent n).continuousOn
      (fun r _ => tent_nonneg n r) ⟨0, ⟨le_rfl, zero_le_one⟩, hzero⟩

def capWeight (n : ℕ) (r : ℝ) : ℝ := tent n r / capMass n

theorem continuous_capWeight (n : ℕ) : Continuous (capWeight n) :=
  (continuous_tent n).div_const _

theorem capWeight_nonneg (n : ℕ) (r : ℝ) : 0 ≤ capWeight n r :=
  div_nonneg (tent_nonneg n r) (capMass_pos n).le

private theorem capWeight_reflect (n : ℕ) (r : ℝ) : capWeight n (1-r) = capWeight n r := by
  simp only [capWeight, tent, sub_sub_cancel, add_comm]

private theorem capWeight_zero {n : ℕ} {r : ℝ} (h₁ : width n ≤ r) (h₂ : width n ≤ 1-r) :
    capWeight n r = 0 := by
  simp only [capWeight, tent, max_eq_right (sub_nonpos.mpr h₁), max_eq_right (sub_nonpos.mpr h₂),
    add_zero, zero_div]

private theorem capWeight_integral (n : ℕ) (b : Angle) :
    (∫ a, capWeight n (subleadingAngle b a) ∂phaseTwo) = 1 := by
  have h := subleadingAngle_integral b (continuous_tent n).measurable
  have hm : (∫ a, tent n (subleadingAngle b a) ∂phaseTwo) = capMass n := by
    unfold capMass
    rw [← h, mul_div_cancel_left₀ _ (by positivity)]
  simp only [capWeight, integral_div, hm, div_self (capMass_pos n).ne']

private def antipode (a : Angle) : Angle :=
  ⟨-a.val, by simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using a.property⟩

private theorem angleOf_neg_eq_antipode (a : Angle) : angleOf (-a.val) = antipode a := by
  simpa only [one_smul, antipode] using angleOf_smul_angle 1 zero_lt_one (antipode a)

private theorem transfer_antipode (a b : Angle) :
    subleadingAngle (antipode a) b = 1 - subleadingAngle a b := by
  unfold subleadingAngle
  change (1 - ⟪-a.val, b.val⟫_ℝ) / 2 = _
  rw [inner_neg_left]
  ring

private theorem transfer_comm (a b : Angle) : subleadingAngle a b = subleadingAngle b a := by
  unfold subleadingAngle
  rw [real_inner_comm]

private theorem dist_sq_eq_transfer (a b : Angle) :
    dist a b ^ 2 = 4 * subleadingAngle a b := by
  change ‖a.val - b.val‖ ^ 2 = _
  rw [norm_sub_sq_real]
  have ha : ‖a.val‖ = 1 := by simp
  have hb : ‖b.val‖ = 1 := by simp
  simp only [ha, hb, one_pow, subleadingAngle]
  ring

def cap (n : ℕ) (a : Angle) : C(Angle, ℂ) :=
  ⟨fun b => (capWeight n (subleadingAngle a b) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_capWeight n).comp (by unfold subleadingAngle; fun_prop))⟩

theorem continuous_cap (n : ℕ) : Continuous (cap n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp ((continuous_capWeight n).comp (by unfold subleadingAngle; fun_prop))

theorem symmetric_cap (n : ℕ) (a : Angle) : symmetricAngle (cap n a) := by
  refine ⟨(cap n a).continuous, fun b => ?_⟩
  change ((capWeight n (subleadingAngle a (angleOf (-b.val))) : ℝ) : ℂ) =
    (capWeight n (subleadingAngle a b) : ℂ)
  rw [angleOf_neg_eq_antipode, transfer_comm a (antipode b), transfer_antipode,
    transfer_comm b a, capWeight_reflect]

theorem norm_cap_integral (n : ℕ) (a : Angle) :
    (∫ b, ‖cap n a b‖ ∂phaseTwo) = 1 := by
  simpa only [cap, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_of_nonneg (capWeight_nonneg n _)]
    using capWeight_integral n a

def smooth (n : ℕ) (u : C(Angle, ℂ)) : C(Angle, ℂ) :=
  ∫ a, u a • cap n a ∂phaseTwo

theorem integrable_smooth_column (n : ℕ) (u : C(Angle, ℂ)) :
    Integrable (fun a => u a • cap n a) phaseTwo :=
  (u.continuous.smul (continuous_cap n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem smooth_apply (n : ℕ) (u : C(Angle, ℂ)) (b : Angle) :
    smooth n u b = ∫ a, capWeight n (subleadingAngle b a) • u a ∂phaseTwo := by
  rw [show smooth n u b = ContinuousMap.evalCLM ℂ b (∫ a, u a • cap n a ∂phaseTwo) from rfl,
    ← (ContinuousMap.evalCLM ℂ b).integral_comp_comm (integrable_smooth_column n u)]
  apply integral_congr_ae
  filter_upwards with a
  change u a * (capWeight n (subleadingAngle a b) : ℂ) = _
  rw [Complex.real_smul, transfer_comm a b, mul_comm]

private theorem smooth_sub (n : ℕ) (u : C(Angle, ℂ)) (b : Angle) :
    (smooth n u - u) b = ∫ a, capWeight n (subleadingAngle b a) • (u a - u b) ∂phaseTwo := by
  have hcap : Continuous (fun a => capWeight n (subleadingAngle b a)) :=
    (continuous_capWeight n).comp (by unfold subleadingAngle; fun_prop)
  have h₁ : Integrable (fun a => capWeight n (subleadingAngle b a) • u a) phaseTwo :=
    (hcap.smul u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun a => capWeight n (subleadingAngle b a) • u b) phaseTwo :=
    (hcap.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMap.sub_apply, smooth_apply]
  simp_rw [smul_sub]
  rw [integral_sub h₁ h₂, integral_smul_const, capWeight_integral, one_smul]

theorem tendsto_smooth (u : C(Angle, ℂ)) (hu : symmetricAngle u) :
    Tendsto (fun n => smooth n u) atTop (𝓝 u) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hUC := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous u.continuous)
  obtain ⟨d, hd, hclose⟩ := hUC (ε/2) (half_pos hε)
  have hwidth : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hwidth.eventually (Iio_mem_nhds (show 0 < d^2/4 by positivity))] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun b => ?_)
    (half_lt_self hε)
  change ‖(smooth n u - u) b‖ ≤ ε/2
  rw [smooth_sub]
  have hcap : Continuous (fun a => capWeight n (subleadingAngle b a)) :=
    (continuous_capWeight n).comp (by unfold subleadingAngle; fun_prop)
  have hnear (a : Angle) (hr : subleadingAngle b a < width n) : ‖u a - u b‖ ≤ ε/2 := by
    have hd' : dist b a < d := by
      have hs := dist_sq_eq_transfer b a
      change width n < d^2/4 at hn
      nlinarith [dist_nonneg (x := b) (y := a)]
    exact le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using hclose hd')
  have hfar (a : Angle) (hr : 1 - subleadingAngle b a < width n) : ‖u a - u b‖ ≤ ε/2 := by
    have hd' : dist (antipode b) a < d := by
      have hs := dist_sq_eq_transfer (antipode b) a
      rw [transfer_antipode] at hs
      change width n < d^2/4 at hn
      nlinarith [dist_nonneg (x := antipode b) (y := a)]
    have hb : u (antipode b) = u b := by
      rw [← angleOf_neg_eq_antipode]
      exact hu.2 b
    exact le_of_lt (by simpa only [dist_eq_norm, hb, norm_sub_rev] using hclose hd')
  calc
    _ ≤ ∫ a, ‖capWeight n (subleadingAngle b a) • (u a-u b)‖ ∂phaseTwo :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ a, (ε/2) * capWeight n (subleadingAngle b a) ∂phaseTwo := by
      apply integral_mono
        ((hcap.smul (u.continuous.sub continuous_const)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hcap).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      intro a
      change ‖capWeight n (subleadingAngle b a) • (u a - u b)‖ ≤
        (ε/2) * capWeight n (subleadingAngle b a)
      rw [norm_smul, Real.norm_of_nonneg (capWeight_nonneg _ _), mul_comm (ε/2)]
      by_cases h₁ : subleadingAngle b a < width n
      · exact mul_le_mul_of_nonneg_left (hnear a h₁) (capWeight_nonneg _ _)
      by_cases h₂ : 1 - subleadingAngle b a < width n
      · exact mul_le_mul_of_nonneg_left (hfar a h₂) (capWeight_nonneg _ _)
      simp [capWeight_zero (not_lt.mp h₁) (not_lt.mp h₂)]
    _ = ε/2 := by rw [integral_const_mul, capWeight_integral, mul_one]

end SubleadingMollifier
end QG.Scalar.Scattering
