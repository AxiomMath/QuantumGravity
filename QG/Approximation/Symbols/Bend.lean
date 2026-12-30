import QG.Approximation.Symbols.Angular
import QG.Approximation.Symbols.Flow

/-! One explicit smooth odd diffeomorphism for every bounded parameter.
Undo the dilation before using the negative angular speed. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel Radial

namespace Direction
variable (D : Direction)

def bend (t : Code) (k : Space3) : Space3 :=
  move ‖k‖ (D.angular t (normalize k)) • normalize k

theorem bend_small (t : Code) {k : Space3} (h : ‖k‖ ≤ 1) : D.bend t k = k := by
  rw [bend, move_inner h, norm_smul_normalize]

theorem bend_ray (t : Code) {n : Space3} (hn : ‖n‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    D.bend t (r • n) = move r (D.angular t n) • n := by
  rcases hr.eq_or_lt with e|h
  · subst r
    simp [bend_small, move_inner]
  have hn' : normalize n = n := by simp [NormedSpace.normalize, hn]
  rw [bend, norm_smul, Real.norm_of_nonneg h.le, hn, mul_one, normalize_smul_of_pos h, hn']

theorem smooth_bend : ContDiff ℝ ∞ (fun x : Code × Space3 => D.bend x.1 x.2) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.2 = 0
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    have h : ‖x.2‖ < 1 := by simp [hx]
    filter_upwards [continuousAt_snd.norm.eventually (eventually_lt_nhds h)] with y hy
    exact D.bend_small _ hy.le
  have hr : ContDiffAt ℝ ∞ (fun y : Code × Space3 => ‖y.2‖) x :=
    contDiffAt_snd.norm ℝ hx
  have hn : ContDiffAt ℝ ∞ (fun y : Code × Space3 => normalize y.2) x :=
    (hr.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_snd
  have ha : ContDiffAt ℝ ∞ (fun y : Code × Space3 => D.angular y.1 (normalize y.2)) x :=
    D.angular_smooth.contDiffAt.comp x (contDiffAt_fst.prodMk hn)
  exact (smooth_move.contDiffAt.comp x (hr.prodMk ha)).smul hn

theorem bend_neg (t : Code) (k : Space3) : D.bend t (-k) = -D.bend t k := by
  simp [bend, normalize_neg, angular_neg]

theorem angular_opposite (t : Code) (n : Space3) :
    D.angular (-t) n = -D.angular t n := by
  rw [angular, angular, ← map_neg]
  congr 1
  ext j
  change (-t.2 j) * _ = - (t.2 j * _)
  rw [neg_mul]

theorem bend_inverse (t : Code) (k : Space3) : D.bend (-t) (D.bend t k) = k := by
  rcases le_or_gt ‖k‖ 1 with h|h
  · rw [bend_small D _ h, bend_small D _ h]
  have hn := norm_normalize (norm_pos_iff.mp (zero_lt_one.trans h))
  conv_lhs => rhs; rw [bend]
  rw [bend_ray D _ hn (zero_le_one.trans (move_gt h _).le), angular_opposite,
    move_add, add_neg_cancel, move_zero, norm_smul_normalize]

def forward (t : Code) (k : Space3) := Real.exp t.1 • D.bend t k

def backward (t : Code) (k : Space3) := D.bend (-t) (Real.exp (-t.1) • k)

theorem forward_neg (t : Code) (k : Space3) : D.forward t (-k) = -D.forward t k := by
  simp [forward, bend_neg]

theorem backward_neg (t : Code) (k : Space3) : D.backward t (-k) = -D.backward t k := by
  simp [backward, bend_neg]

theorem backward_forward (t : Code) (k : Space3) : D.backward t (D.forward t k) = k := by
  rw [forward, backward, Real.exp_neg, inv_smul_smul₀ (Real.exp_pos _).ne', bend_inverse]

theorem forward_backward (t : Code) (k : Space3) : D.forward t (D.backward t k) = k := by
  have h := D.bend_inverse (-t)
  rw [neg_neg] at h
  rw [forward, backward, h, Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne']

theorem smooth_forward : ContDiff ℝ ∞ (fun x : Code × Space3 => D.forward x.1 x.2) :=
  contDiff_fst.fst.exp.smul D.smooth_bend

theorem invParam : ContDiff ℝ ∞ (fun x : Code × Space3 => (-x.1,Real.exp (-x.1.1) • x.2)) := by
  apply ContDiff.prodMk
  · exact contDiff_fst.neg
  · exact contDiff_fst.fst.neg.exp.smul contDiff_snd

theorem smooth_backward : ContDiff ℝ ∞ (fun x : Code × Space3 => D.backward x.1 x.2) := by
  have hs := D.smooth_bend.comp invParam
  simp only [Function.comp_def] at hs
  exact hs

def flow : ShapeFlow where
  pole := D.pole
  unit := D.unit
  freq := D.freq
  independent := D.independent
  range := D.range
  cutoff := cutoff
  smooth _ := smooth_cutoff.of_le (by simp)
  edges := ⟨cutoff_zero, cutoff_one⟩
  change θ := D.forward (encode θ)
  regular θ _ := (D.smooth_forward.of_le (by simp)).comp
    (contDiff_const.prodMk contDiff_id)
  radial θ hθ n hn r hr := by
    let b := D.angular (encode θ) n
    refine ⟨fun t => move r (b*t), by simp, ?_, ?_⟩
    · intro t _
      rw [← D.angular_eq ⟨θ,hθ⟩ n]
      exact move_deriv r b t
    · simp only [forward, bend_ray D _ hn hr, smul_smul, mul_one]
      rfl

theorem flow_far (t : Code) (k : Space3) (h : 2 ≤ ‖k‖)
    (ht : 2 ≤ ‖k‖ * Real.exp (D.angular t (normalize k))) :
    D.forward t k = Real.exp (t.1 + D.angular t (normalize k)) • k := by
  rw [forward, bend, move_far h ht, mul_comm ‖k‖, ← smul_smul,
    norm_smul_normalize, smul_smul, Real.exp_add]

end Direction

theorem shape_flow_exists : Nonempty ShapeFlow :=
  direction_exists.map Direction.flow

end QG.Approximation
