import QG.Approximation.Symbols.Amplitudes

/-! Real even tensor polarizations adapted to the derivative probes. At a unit direction the symmetric trace-free transverse matrix pairs with the probe to the fourth power of its transverse length. -/

noncomputable section
open Finset NormedSpace
open scoped Topology InnerProductSpace ContDiff
namespace QG.Approximation
open ScalarModel

def perpendicular (n w : Space3) := w - ⟪n,w⟫_ℝ • n

def screen (n w : Space3) (i j : Axis) :=
  2 * (perpendicular n w) i * (perpendicular n w) j -
    ‖perpendicular n w‖^2 * (kr i j - n i * n j)

def OverLine (x y : Space3) := ∃ a : ℝ, x = a • y

theorem dot_sum (x y : Space3) : ∑ i, x i * y i = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_eq_re_inner]
  simp [RCLike.inner_apply,mul_comm]

theorem perpendicular_neg (n w : Space3) : perpendicular (-n) w = perpendicular n w := by
  simp [perpendicular]

theorem perpendicular_zero {n w : Space3} (hn : ‖n‖ = 1) :
    perpendicular n w = 0 ↔ OverLine w n := by
  rw [perpendicular,sub_eq_zero]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨r,rfl⟩
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]

theorem perpendicular_spec {n : Space3} (hn : ‖n‖ = 1) (w : Space3) :
    ⟪n,perpendicular n w⟫_ℝ = 0 ∧ ⟪w,perpendicular n w⟫_ℝ = ‖perpendicular n w‖^2 ∧
    ‖perpendicular n w‖^2 = ‖w‖^2 - ⟪n,w⟫_ℝ^2 := by
  unfold perpendicular
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,hn,real_inner_comm w n,
    mul_one,sq_abs]
  constructor
  · ring
  constructor <;> ring

theorem screen_symm (n w : Space3) (i j : Axis) : screen n w i j = screen n w j i := by
  have he : kr i j = kr j i := by simp [kr,eq_comm]
  rw [screen,screen,he]
  ring

theorem screen_even (n w : Space3) (i j : Axis) : screen (-n) w i j = screen n w i j := by
  simp [screen,perpendicular_neg]

theorem screen_trace {n : Space3} (hn : ‖n‖ = 1) (w : Space3) :
    ∑ i, screen n w i i = 0 := by
  simp only [screen,mul_assoc,sum_sub_distrib,← mul_sum,dot_sum,real_inner_self_eq_norm_sq,
    kr,ite_true,sum_const,card_univ,Fintype.card_fin,hn]
  ring

theorem screen_apply (n w x : Space3) (j : Axis) :
    ∑ i, x i * screen n w i j = 2 * ⟪x,perpendicular n w⟫_ℝ * (perpendicular n w) j -
      ‖perpendicular n w‖^2 * (x j - ⟪x,n⟫_ℝ * n j) := by
  rw [← dot_sum,← dot_sum,mul_sum,sum_mul,sum_mul,
    show x j = ∑ i, x i * kr i j by simp [kr],← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold screen; ring

theorem screen_transverse {n : Space3} (hn : ‖n‖ = 1) (w : Space3) (j : Axis) :
    ∑ i, n i * screen n w i j = 0 := by
  rw [screen_apply,(perpendicular_spec hn w).1,real_inner_self_eq_norm_sq,hn]
  ring

theorem screen_probe {n : Space3} (hn : ‖n‖ = 1) (w : Space3) :
    ∑ i, ∑ j, w i * w j * screen n w i j = ‖perpendicular n w‖^4 := by
  have he (i : Axis) : ∑ j, w i * w j * screen n w i j =
      w i * (‖perpendicular n w‖^2 * (perpendicular n w) i) := by
    simp_rw [mul_assoc,screen_symm n w i]
    rw [← mul_sum,screen_apply,(perpendicular_spec hn w).2.1,real_inner_comm n w]
    simp only [perpendicular,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  simp_rw [he,← mul_assoc,mul_comm (w _) (‖perpendicular n w‖^2),mul_assoc]
  rw [← mul_sum,dot_sum,(perpendicular_spec hn w).2.1]
  ring

theorem screen_smooth (w : Space3) (i j : Axis) :
    ContDiff ℝ ∞ (fun n => screen n w i j) := by
  have hc (a : Axis) : ContDiff ℝ ∞ (fun x : Space3 => x a) := by
    have h : ContDiff ℝ ∞ (fun x : Space3 => ⟪x,axis a⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
    simpa [axis,EuclideanSpace.inner_single_right] using h
  have hu : ContDiff ℝ ∞ (fun n => perpendicular n w) :=
    contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)
  simp only [screen,← real_inner_self_eq_norm_sq]
  exact ((contDiff_const.mul ((hc i).comp hu)).mul ((hc j).comp hu)).sub
    ((hu.inner ℝ hu).mul (contDiff_const.sub ((hc i).mul (hc j))))

end QG.Approximation
