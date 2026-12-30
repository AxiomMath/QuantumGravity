import QG.Canonical.AppliedStress

/-! The normalized space and time profiles used by the resolved stress split rows. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false

/-- Temporal dilation preserves smoothness, positivity and the unit integral. -/
theorem labSplit_timeShape (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) :
    bump1 (timeBump R ρ) ρ := by
  refine ⟨?_, ?_, fun s => div_nonneg (R.time.2.2.1 _) hρ.le, ?_⟩
  · intro n
    exact ((R.time.1 n).comp (contDiff_id.div_const ρ)).div_const ρ
  · intro s hs
    have hscaled : s / ρ ∈ tsupport R.f := by
      apply tsupport_comp_subset_preimage R.f (continuous_id.div_const ρ)
      exact tsupport_comp_subset (g := fun z : ℝ => z / ρ) (zero_div ρ) (fun z : ℝ => R.f (z / ρ)) hs
    have hbase := R.time.2.1 hscaled
    exact ⟨by simpa only [neg_one_mul] using (lt_div_iff₀ hρ).1 hbase.1,
      by simpa only [one_mul] using (div_lt_iff₀ hρ).1 hbase.2⟩
  · change (∫ s, R.f (s / ρ) / ρ) = 1
    rw [integral_div, Measure.integral_comp_div, abs_of_pos hρ, R.time.2.2.2,
      smul_eq_mul, mul_one, div_self hρ.ne']

private theorem labSplit_centerSupport (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    tsupport (centerBump R ρ r) ⊆ Metric.ball r ρ := by
  intro y hy
  have hscaled : ρ⁻¹ • (y - r) ∈ tsupport (R.u : Space3 → ℝ) := by
    apply tsupport_comp_subset_preimage (R.u : Space3 → ℝ)
      (show Continuous (fun z : Space3 => ρ⁻¹ • (z - r)) by fun_prop)
    exact tsupport_comp_subset (g := fun z : ℝ => z / ρ ^ 3) (zero_div _)
      (fun z : Space3 => R.u (ρ⁻¹ • (z - r))) hy
  have hbase := R.space.2.2.1 hscaled
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρ)] at hbase
  rw [Metric.mem_ball, dist_eq_norm]
  simpa only [mul_one] using (inv_mul_lt_iff₀ hρ).1 hbase

private theorem labSplit_centerCompact (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    HasCompactSupport (centerBump R ρ r) :=
  (isCompact_closedBall r ρ).of_isClosed_subset (isClosed_tsupport _)
    ((labSplit_centerSupport R hρ r).trans Metric.ball_subset_closedBall)

/-- Schwartz test obtained by dilating the fixed spatial profile about the given centre. -/
def labSplitSpace (R : Smoothing) (ρ : ℝ) (hρ : 0 < ρ) (r : Space3) : Test :=
  (labSplit_centerCompact R hρ r).toSchwartzMap
    (((R.u.smooth ⊤).comp
      (show ContDiff ℝ ∞ (fun z : Space3 => ρ⁻¹ • (z - r)) by fun_prop)).div_const (ρ ^ 3))

theorem labSplit_centerFormula (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r y : Space3) :
    labSplitSpace R ρ hρ r y = centerBump R ρ r y := rfl

/-- Spatial dilation in three dimensions preserves the unit integral. -/
theorem labSplit_centerShape (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) :
    unitBump (labSplitSpace R ρ hρ r) ρ r := by
  have hformula : (labSplitSpace R ρ hρ r : Space3 → ℝ) = centerBump R ρ r :=
    funext (labSplit_centerFormula R hρ r)
  unfold unitBump
  rw [hformula]
  refine ⟨hρ, labSplit_centerCompact R hρ r, labSplit_centerSupport R hρ r,
    fun y => div_nonneg (R.space.2.2.2.1 _) (pow_nonneg hρ.le _), ?_⟩
  change (∫ y, R.u (ρ⁻¹ • (y - r)) / ρ ^ 3) = 1
  rw [integral_div, integral_sub_right_eq_self (fun y : Space3 => R.u (ρ⁻¹ • y)) r,
    Measure.integral_comp_inv_smul_of_nonneg volume (R.u : Space3 → ℝ) hρ.le,
    finrank_euclideanSpace_fin, R.space.2.2.2.2, smul_eq_mul, mul_one,
    div_self (pow_ne_zero _ hρ.ne')]

/-- The stage probe uses the prescribed reciprocal spatial width. -/
def labSplitBump (R : Smoothing) (n : ℕ) (r : Space3) : Test :=
  labSplitSpace R ((n + 1 : ℝ)⁻¹) (by positivity) r

theorem labSplit_bump (R : Smoothing) (n : ℕ) (a : Space3) :
    unitBump (labSplitBump R n a) ((n + 1 : ℝ)⁻¹) a ∧
      (∀ y, labSplitBump R n a y = (n + 1 : ℝ) ^ 3 * R.u ((n + 1 : ℝ) • (y - a))) := by
  refine ⟨labSplit_centerShape R (by positivity) a, fun y => ?_⟩
  change centerBump R ((n + 1 : ℝ)⁻¹) a y = _
  rw [centerBump, inv_inv, inv_pow, div_inv_eq_mul, mul_comm]

end QG.Scalar.Fields
