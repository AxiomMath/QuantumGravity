import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid

/-! Restoration of the forward and inverse motions by agreement at the two required precisions on incoming columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition
open QG.Scalar.Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- Agreement on the common incoming frame lets the motion and its
inverse use the restored pair of unitaries. -/
theorem broad_restore_pair {c : Constants} {L : ℕ → ℝ} {a : ℕ → Amp}
    {U V : ℕ → Unitary completedHilbert completedHilbert} (hL : Tendsto L atTop atTop)
    (h : BroadColumnPrice c L a (fun n u => ‖U n u - V n u‖)) :
    ∀ g, (BroadMotion (base c) completedSectors L a g V →
      BroadMotion (base c) completedSectors L a g U) ∧
      (BroadMotion (base c) completedSectors L g a (fun n => (V n).symm) →
        BroadMotion (base c) completedSectors L g a (fun n => (U n).symm)) := by
  have hNorm (X Y : Unitary completedHilbert completedHilbert) (u : completedHilbert.E) :
      ‖(X.trans Y.symm) u - u‖ = ‖X u - Y u‖ := by
    change ‖Y.symm (X u) - u‖ = _
    calc
      _ = ‖Y.symm (X u) - Y.symm (Y u)‖ := by rw [LinearIsometryEquiv.symm_apply_apply]
      _ = _ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hBefore : BroadMotion (base c) completedSectors L a a (fun n => (U n).trans (V n).symm) := by
    apply broadMotion_of_column_price hL
    convert h using 1
    exact funext fun n => funext fun u => hNorm (U n) (V n) u
  have hAfter : BroadMotion (base c) completedSectors L a a (fun n => (V n).trans (U n).symm) := by
    apply broadMotion_of_column_price hL
    convert h using 1
    exact funext fun n => funext fun u =>
      (hNorm (V n) (U n) u).trans (norm_sub_rev (V n u) (U n u))
  intro g
  constructor
  · intro hMotion
    apply (hBefore.trans hL hMotion).congr EventuallyEq.rfl
    exact Eventually.of_forall fun n v => (V n).apply_symm_apply (U n v)
  · intro hMotion
    apply (hMotion.trans hL hAfter).congr EventuallyEq.rfl
    exact Eventually.of_forall fun n v => congrArg (U n).symm ((V n).apply_symm_apply v)

end QG.Scalar.Dynamics.Radiation
