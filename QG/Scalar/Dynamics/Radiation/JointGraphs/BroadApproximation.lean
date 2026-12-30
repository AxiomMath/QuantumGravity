import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl

/-! Stability of the joint correction under grouping of ordered terms and
arbitrary-order replacement in the Hilbert norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open Einstein (JointColumn)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}

variable {u v : ℕ → H.E}

open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

theorem BroadApproxColumn.congr (h : BroadApproxColumn E L u) (he : u =ᶠ[atTop] v) :
    BroadApproxColumn E L v := by
  intro p hp
  obtain ⟨w,hw,hE⟩ := h p hp
  refine ⟨w,hw,?_⟩
  filter_upwards [he,hE] with n he hn
  rwa [← he]

theorem BroadApproxColumn.add (h : BroadApproxColumn E L u) (g : BroadApproxColumn E L v)
    (hL : Tendsto L atTop atTop) : BroadApproxColumn E L (fun n => u n + v n) := by
  intro p hp
  obtain ⟨x,hx,h₁⟩ := h (p+1) (by positivity)
  obtain ⟨y,hy,h₂⟩ := g (p+1) (by positivity)
  have hNeg := hy.smul (q := fun _ => (-1:ℂ)) zero_le_one (.of_forall fun _ => by simp)
  refine ⟨fun n => x n + y n,by simpa only [neg_one_smul,sub_neg_eq_add] using hx.sub hNeg,?_⟩
  filter_upwards [h₁,h₂,hL.eventually_ge_atTop 2] with n he hf hl
  rw [show u n + v n - (x n + y n) = u n - x n + (v n - y n) by abel]
  exact (norm_add_le _ _).trans ((add_le_add he hf).trans (broadVacuum_error_sum hl))

theorem BroadApproxColumn.smul (h : BroadApproxColumn E L u)
    (hL : Tendsto L atTop atTop) (a : ℂ) :
    BroadApproxColumn E L (fun n => a • u n) := by
  intro p hp
  obtain ⟨x,hx,h₁⟩ := h (p+1) (by positivity)
  refine ⟨fun n => a • x n,hx.smul (norm_nonneg a) (.of_forall fun _ => le_rfl),?_⟩
  filter_upwards [h₁,hL.eventually_ge_atTop ‖a‖,hL.eventually_gt_atTop 0] with n he ha hl
  rw [← smul_sub,norm_smul]
  refine (mul_le_mul ha he (norm_nonneg _) hl.le).trans_eq ?_
  rw [mul_comm, ← Real.rpow_add_one hl.ne',show -(p+1)+1 = -p by ring]

theorem broad_approx_of_rapid (E : Spectrum H)
    (h : ∀ p > (0:ℝ), ∀ᶠ n in atTop, ‖u n‖ ≤ L n^(-p)) : BroadApproxColumn E L u := by
  intro p hp
  refine ⟨fun _ => 0,?_,by simpa only [sub_zero] using h p hp⟩
  intro m ξ _
  exact ⟨0,le_rfl,Eventually.of_forall fun _ =>
    ⟨0,graphMem.mpr ((E.power m).graph.zero_mem),by simp⟩⟩

end QG.Scalar.Dynamics.Radiation
