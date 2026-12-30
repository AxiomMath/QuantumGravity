import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockFrame
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Integration.Emission.RegisteredSignedWait

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private QG.Scalar.Integration.RegisteredCutOrders.free_joint from QG.Scalar.Integration.Emission.RegisteredSignedWait

set_option autoImplicit false

/-- Signed free flight at arbitrary dates preserves the joint column prices. -/
theorem JointColumn.responseFree {c : Constants} {x : Realized c} {S : Sectors x.H}
    {L : ℕ → ℝ} {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hF : x.F = S.fock c.hbar) (t : ℕ → ℝ) :
    JointColumn (S.jointEnergy c.hbar 1) L (fun n => Fields.responseFree x (t n) (v n)) := by
  intro m p hp
  obtain ⟨C, hC, hGraph⟩ := hv m p hp
  refine ⟨C, hC, hGraph.mono fun n ⟨y, hy, hPrice⟩ => ?_⟩
  refine ⟨Fields.responseFree x (t n) y, ?_, by simpa only [LinearIsometryEquiv.norm_map] using hPrice⟩
  change Graph ((S.jointEnergy c.hbar 1).power m) (x.F.free (t n) (v n)) (x.F.free (t n) y)
  rw [hF]
  exact QG.Scalar.Integration.RegisteredCutOrders.free_joint S c.hbar m (t n) hy

/-- The ordinary free-energy marginal has the same column prices
as the joint energy and occupation graph. -/
theorem JointColumn.ordinary {c : Constants} {x : Realized c} {S : Sectors x.H}
    {L : ℕ → ℝ} {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    (hF : x.F = S.fock c.hbar) : JointColumn x.F.energy L v := by
  intro m p hp
  obtain ⟨C, hC, hGraph⟩ := hv m p hp
  refine ⟨C, hC, hGraph.mono fun n ⟨y, hy, hPrice⟩ => ?_⟩
  obtain ⟨z, hz, hBound⟩ := free_of_joint_graph S c.quantum m hy
  rw [hF]
  exact ⟨z, hz, hBound.trans hPrice⟩

end QG.Scalar.Dynamics.Einstein
