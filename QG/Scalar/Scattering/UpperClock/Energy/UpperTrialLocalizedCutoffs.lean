import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialProfiles
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A smooth larger cutoff and the radial position window of the
localized upper trial. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion

/-- The two flat ramps leave the entire closed exterior taper unchanged. -/
def trialPrimeTheta (j : ℕ) (w : ℝ) : ℝ :=
  Real.smoothTransition (4 * (w / Real.exp (-(j : ℝ)^4)) - 3) *
    Real.smoothTransition (3 - 2 * (w / bandScale j ^ 16))

theorem trialPrimeTheta_contDiff (j : ℕ) (m : ℕ) : ContDiff ℝ m (trialPrimeTheta j) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem trialPrimeTheta_range (j : ℕ) (w : ℝ) : trialPrimeTheta j w ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem trialPrimeTheta_core (j : ℕ) {w : ℝ}
    (hw : w ∈ Icc (Real.exp (-(j : ℝ)^4)) (bandScale j ^ 16)) :
    trialPrimeTheta j w = 1 := by
  have hl : 1 ≤ w / Real.exp (-(j : ℝ)^4) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [one_mul] using hw.1)
  have hu : w / bandScale j ^ 16 ≤ 1 :=
    (div_le_iff₀ (by unfold bandScale; positivity)).mpr (by simpa only [one_mul] using hw.2)
  rw [trialPrimeTheta, Real.smoothTransition.one_of_one_le (by linarith [hl]),
    Real.smoothTransition.one_of_one_le (by linarith [hu]), one_mul]

theorem trialPrimeTheta_support (j : ℕ) :
    tsupport (trialPrimeTheta j) ⊆ Ioo (Real.exp (-(j : ℝ)^4) / 2) (2 * bandScale j ^ 16) := by
  let l := Real.exp (-(j : ℝ)^4)
  let u := bandScale j ^ 16
  have hl : 0 < l := Real.exp_pos _
  have hu : 0 < u := by unfold u bandScale; positivity
  have h : tsupport (trialPrimeTheta j) ⊆ Icc ((3/4)*l) ((3/2)*u) := by
    apply closure_minimal _ isClosed_Icc
    intro w hw
    change trialPrimeTheta j w ≠ 0 at hw
    constructor
    · by_contra! he
      have he' := (div_lt_iff₀ hl).mpr he
      have hzero : 4 * (w / l) - 3 ≤ 0 := by linarith
      rw [trialPrimeTheta, Real.smoothTransition.zero_of_nonpos hzero, zero_mul] at hw
      exact hw rfl
    · by_contra! he
      have he' := (lt_div_iff₀ hu).mpr he
      have hzero : 3 - 2 * (w / u) ≤ 0 := by linarith
      rw [trialPrimeTheta, Real.smoothTransition.zero_of_nonpos hzero, mul_zero] at hw
      exact hw rfl
  intro w hw
  exact ⟨(by linarith : l/2 < (3/4)*l).trans_le (h hw).1,
    (h hw).2.trans_lt (by linarith : (3/2)*u < 2*u)⟩

/-- The full closed annulus of the exterior taper is contained
in the region on which the larger cutoff is identically one. -/
theorem trialTheta_support (F : Profiles) {j : ℕ} (hj : 3 ≤ j) :
    tsupport (theta F j) ⊆ Icc (Real.exp (-(j : ℝ)^4)) (bandScale j ^ 16) := by
  have hP : 1 < bandScale j := by
    unfold bandScale
    exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < j)) _)
  have hb : 0 < 8 * Real.log (bandScale j) := mul_pos (by norm_num) (Real.log_pos hP)
  have hu : 0 < bandScale j ^ 16 := pow_pos (zero_lt_one.trans hP) _
  apply closure_minimal _ isClosed_Icc
  intro w hw
  change theta F j w ≠ 0 at hw
  have hp : 0 < w := by
    by_contra! he
    exact hw (by simp [theta, he])
  rw [theta, ite_eq_right hp.not_ge] at hw
  dsimp only at hw
  constructor
  · by_contra! he
    have hl : w * Real.exp ((j : ℝ)^4) ≤ 1 := by
      calc
        _ ≤ Real.exp (-(j : ℝ)^4) * Real.exp ((j : ℝ)^4) :=
          mul_le_mul_of_nonneg_right he.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact hw (by rw [F.stepLower _ hl, zero_mul])
  · by_contra! he
    have hlog := Real.log_le_log hu he.le
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have ht : 1 ≤ (Real.log w - 8 * Real.log (bandScale j)) / (8 * Real.log (bandScale j)) :=
      (le_div_iff₀ hb).mpr (by linarith)
    exact hw (by rw [F.turnUpper _ ht, Real.cos_pi_div_two, mul_zero])

theorem trialPrimeTheta_mul_theta (F : Profiles) {j : ℕ} (hj : 3 ≤ j) (w : ℝ) :
    trialPrimeTheta j w * theta F j w = theta F j w := by
  by_cases h : theta F j w = 0
  · rw [h, mul_zero]
  · rw [trialPrimeTheta_core j (trialTheta_support F hj (subset_closure h)), one_mul]

/-- A radial smooth position window equal to one on the closed unit ball. -/
def trialPositionBump (x : Space3) : ℝ := Real.smoothTransition (2 - ‖x‖^2)

theorem trialPositionBump_contDiff (m : ℕ) : ContDiff ℝ m trialPositionBump := by
  unfold trialPositionBump
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem trialPositionBump_range (x : Space3) : trialPositionBump x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem trialPositionBump_one {x : Space3} (hx : ‖x‖ ≤ 1) : trialPositionBump x = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

theorem trialPositionBump_zero {x : Space3} (hx : 2 ≤ ‖x‖) : trialPositionBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem trialPositionBump_scaled_integrable (A : ℝ) (hA : 0 < A) :
    Integrable (fun x : Space3 => trialPositionBump (A⁻¹ • x)) := by
  have hc : Continuous (fun x : Space3 => trialPositionBump (A⁻¹ • x)) :=
    (trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul A⁻¹)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*A))
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  refine hx (trialPositionBump_zero ?_)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hA).mpr h.le

end QG.Scalar.Scattering
