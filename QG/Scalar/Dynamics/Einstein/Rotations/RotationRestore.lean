import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct

/-! Restore the physical rotation and its inverse from rapid agreement
on incoming joint columns. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry (tangentId tangentBound_id)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U V : ℕ → Unitary completedHilbert completedHilbert}

/-- Rapid agreement with the identity supplies the identity tangent and a
zero correction in the common laboratory frame. -/
theorem rotation_identity (h : RotationPrice c L a (fun n w => ‖U n w - w‖)) :
    RotationCut c L a a U := by
  refine ⟨fun _ => tangentId, ?_, fun _ => LinearIsometryEquiv.refl ℂ completedHilbert.E,
    ?_, fun _ hv => hv, fun _ hv => hv, ?_⟩
  · refine ⟨⟨1, .of_forall fun _ => tangentBound_id⟩, ?_⟩
    intro u _
    change Tendsto (fun _ : ℕ => normAmp (u - u)) atTop (𝓝 0)
    rw [sub_self, normAmp_zero]
    exact tendsto_const_nhds
  · intro n f _ s v
    rfl
  · intro v hv p hp
    refine ⟨fun n => v n - v n, hv.sub hv, ?_⟩
    filter_upwards [h v hv p hp] with n hn
    let F : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (a n)
    change ‖F.symm (U n (F (v n))) - (v n - (L n : ℂ)⁻¹ • (v n - v n))‖ ≤ (L n)^(-p)
    change ‖U n (F (v n)) - F (v n)‖ ≤ (L n)^(-p) at hn
    rw [sub_self, smul_zero, sub_zero]
    calc
      _ = ‖F.symm (U n (F (v n))) - F.symm (F (v n))‖ := by rw [F.symm_apply_apply]
      _ = ‖U n (F (v n)) - F (v n)‖ := by rw [← map_sub, F.symm.norm_map]
      _ ≤ _ := hn

/-- The relative unitary has the identity tangent on the common incoming
frame, so the cut can be restored in either direction. -/
theorem rotation_restore (hL : Tendsto L atTop atTop)
    (h : RotationPrice c L a (fun n w => ‖U n w - V n w‖)) :
    ∀ g, (RotationCut c L a g V → RotationCut c L a g U) ∧
      (RotationCut c L g a (fun n => (V n).symm) → RotationCut c L g a (fun n => (U n).symm)) := by
  have hNorm (X Y : Unitary completedHilbert completedHilbert) (w : completedHilbert.E) :
      ‖(X.trans Y.symm) w - w‖ = ‖X w - Y w‖ := by
    change ‖Y.symm (X w) - w‖ = _
    calc
      _ = ‖Y.symm (X w) - Y.symm (Y w)‖ := by rw [Y.symm_apply_apply]
      _ = _ := by rw [← map_sub, Y.symm.norm_map]
  have hBefore : RotationCut c L a a (fun n => (U n).trans (V n).symm) := by
    apply rotation_identity
    intro v hv p hp
    filter_upwards [h v hv p hp] with n hn
    exact (hNorm (U n) (V n) _).trans_le hn
  intro g
  have hForward (hCut : RotationCut c L a g V) : RotationCut c L a g U :=
    (hBefore.trans hCut hL).congr EventuallyEq.rfl EventuallyEq.rfl
      (.of_forall fun n v => (V n).apply_symm_apply (U n v))
  exact ⟨hForward, fun hCut => (hForward (hCut.symm hL)).symm hL⟩

end QG.Scalar.Dynamics.Einstein
