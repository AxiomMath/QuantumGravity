import QG.Approximation.Symbols.Directional
import QG.Approximation.Symbols.Shear

/-! One exterior threshold per box and the cancellation of the half-density against the radial weight of a broad frequency profile. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

variable {b : ℕ}

def outsideRadius (b : ℕ) := 2 * Real.exp (b * Real.exp 1)

theorem outsideRadius_ge (b : ℕ) : 2 ≤ outsideRadius b :=
  le_mul_of_one_le_right zero_le_two (Real.one_le_exp (by positivity))

theorem logShift_bound (D : ShapeFlow) (θ : Shape b) {n : Space3} (hn : ‖n‖ = 1) :
    |logShift D (parameter θ).val n| ≤ b + b * Real.exp 1 :=
  (abs_add_le _ _).trans (add_le_add (abs_le.mpr (θ 0).property) (speed_bound D θ hn))

namespace Direction
variable (D : Direction)

theorem angular_speed (θ : Parameter) (n : Space3) :
    D.angular (encode θ.val) n = speed D.flow θ.val n := D.angular_eq θ n

theorem flow_exterior (θ : Shape b) (k : Space3) (h : outsideRadius b ≤ ‖k‖) :
    D.flow.change (parameter θ).val k =
      Real.exp (logShift D.flow (parameter θ).val (normalize k)) • k := by
  have hk := (outsideRadius_ge b).trans h
  have hn := norm_normalize (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_two hk))
  have ha : 2 ≤ ‖k‖ * Real.exp (speed D.flow (parameter θ).val (normalize k)) := by
    calc
      2 = 2 * Real.exp (b * Real.exp 1) * Real.exp (-(b * Real.exp 1)) := by
        rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ _ := mul_le_mul h (Real.exp_le_exp.mpr
        (abs_le.mp (speed_bound D.flow θ hn)).1) (by positivity) (norm_nonneg _)
  rw [logShift,← angular_speed]
  rw [← angular_speed] at ha
  exact D.flow_far _ _ hk ha

theorem logShift_smooth (θ : Parameter) {x : Space3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => logShift D.flow θ.val (normalize y)) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : Space3 => NormedSpace.normalize y) x :=
    ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  simp_rw [logShift,← angular_speed]
  exact contDiffAt_const.add (D.angular_smooth.contDiffAt.comp x (contDiffAt_const.prodMk hn))

theorem det_exterior (θ : Shape b) {x : Space3} (h : outsideRadius b < ‖x‖) :
    (fderiv ℝ (D.flow.change (parameter θ).val) x).det =
      Real.exp (logShift D.flow (parameter θ).val (normalize x)) ^ 3 := by
  have hx := norm_pos_iff.mp (zero_lt_two.trans_le ((outsideRadius_ge b).trans h.le))
  refine radial_det (a := fun y => Real.exp (logShift D.flow (parameter θ).val (normalize y)))
    ((D.logShift_smooth _ hx).exp.differentiableAt (by simp)) (Real.exp_pos _)
    (fun r hr => by rw [normalize_smul_of_pos hr]) ?_
  exact (continuousAt_id.norm.eventually (eventually_gt_nhds h)).mono fun k hk =>
    D.flow_exterior θ k hk.le

end Direction

def halfProfile (d : ℕ) (r : ℝ) (k : Space3) :=
  (Real.log ‖k‖ - Real.log r) ^ d / Real.sqrt (‖k‖ ^ 3)

theorem halfProfile_shift (d : ℕ) (r t : ℝ) (k : Space3) (hk : k ≠ 0) :
    Real.sqrt (Real.exp t ^ 3) * halfProfile d r (Real.exp t • k) =
      (t + Real.log ‖k‖ - Real.log r) ^ d / Real.sqrt (‖k‖ ^ 3) := by
  rw [halfProfile,norm_smul,Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hk),Real.log_exp,
    mul_pow,Real.sqrt_mul (by positivity)]
  have h : Real.sqrt (Real.exp t ^ 3) ≠ 0 := by positivity
  field_simp

theorem Direction.broad_profile (D : Direction) (θ : Shape b) (d : ℕ) (r R : ℝ)
    (hR : 0 < R) {k : Space3} (h : outsideRadius b < ‖R • k‖) :
    let y := D.flow.change (parameter θ).val (R • k)
    Real.sqrt |(fderiv ℝ (D.flow.change (parameter θ).val) (R • k)).det| *
      halfProfile d r (R⁻¹ • y) =
      (directional D.flow b (angle D.flow (normalize k)) θ + Real.log ‖k‖ - Real.log r) ^ d /
        Real.sqrt (‖k‖ ^ 3) := by
  have hk : k ≠ 0 := by
    intro he
    rw [he,smul_zero,norm_zero] at h
    linarith [outsideRadius_ge b]
  dsimp only
  rw [D.det_exterior θ h,abs_of_pos (by positivity),D.flow_exterior θ _ h.le,
    normalize_smul_of_pos hR,smul_comm (R⁻¹),inv_smul_smul₀ hR.ne',
    halfProfile_shift d r _ k hk,directional_value _ θ (norm_normalize hk)]

end QG.Approximation
