import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseAligned
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMovingSteps
import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingChange

/-! Recover sharp strength coefficients in every normalized graph
from signed comparisons of the actual turn, using a single overlap
for both orientations of its cubic representative. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem response_moving_comparison {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U V : ℕ → ℝ → Unitary H H} {o : H.E} (hE : E.nonnegative) (ho : ‖o‖ = 1)
    (hc : ScaleColumn E s 1 (fun _ => o))
    (hT : ScaleTransport E s (fun n => U n 0) (fun n => U n 0))
    (h : ScaleCubic E s V) (g : ScaleCubic E s (fun n t => (V n t).symm))
    (he : ∀ n, V n 0 = U n 0)
    (hp : ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ (s.L n)⁻¹ →
      ∃ α : ℂ, ‖α‖ = 1 ∧ ∀ v, U n t v = α • V n t v)
    (hs : ∀ k : ℕ, 1 ≤ k →
      let a := fun n => ((s.L n)^k)⁻¹
      ResponseComparedSteps E s k (fun n => U n 0)
        (fun n => U n (a n)) (fun n => U n (-a n))) :
    ScaleMoving E s U := by
  have hV : ScaleTransport E s (fun n => V n 0) (fun n => V n 0) := by
    simpa only [he] using hT
  have hy (n : ℕ) : ‖V n 0 o‖ = 1 := ((V n 0).norm_map o).trans ho
  refine ScaleMoving.of_phase (scale_moving_of_steps hE ho hc hV h g ?_) ?_
  · intro v hv k hk
    let a := fun n => ((s.L n)^k)⁻¹
    apply (hs k hk).aligned (A := fun n => V n 0) (B := fun n => V n (a n))
      (C := fun n => V n (-a n)) (y := fun n => V n 0 o) ho hc hy hv
    · exact .of_forall fun n => ⟨1,norm_one,fun u => by rw [he,one_smul]⟩
    · filter_upwards [hp,response_step_window s hk] with n hn ha
      exact hn _ ha.2
    · filter_upwards [hp,response_step_window s hk] with n hn ha
      exact hn _ (by rw [abs_neg]; exact ha.2)
  · filter_upwards [hp,s.large.eventually_gt_atTop 0] with n hn hl
    have h₀ := inv_pos.mpr hl
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h₀] with t ht
    exact hn t (by simpa only [Real.dist_eq,sub_zero] using
      (Metric.mem_ball.mp ht).le)

end QG.Scalar.Dynamics.Einstein
