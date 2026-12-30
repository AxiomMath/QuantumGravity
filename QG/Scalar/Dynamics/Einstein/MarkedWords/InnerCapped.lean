import QG.Scalar.Dynamics.Einstein.MarkedWords.InnerTotal
import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion

/-! Joint ordinary and clipped-square caps for the signed inner rotation. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage

set_option autoImplicit false

/-- The two tails control the error of the joint spectral projection for either sign. -/
theorem inner_capped_motion {c : Constants} {n j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily n} (Z : Choice c cube 25 ε j₀ W) (s : Bool) :
    CappedMotion c (fun _ => if s then Z.inner.map else Z.inner.map.symm) := by
  let U : Unitary completedHilbert completedHilbert := if s then Z.inner.map else Z.inner.map.symm
  let E : Spectrum completedHilbert := (base c).F.energy
  let F := clippedSquareSpectrum completedSectors c.hbar
  have hSquare : SquareMotion F U := by
    cases s
    · exact (clipped_inner Z).2
    · exact (clipped_inner Z).1
  intro K hK
  obtain ⟨B, hB, hEnergyTail⟩ := inner_total_tail Z s K hK
  obtain ⟨C, _, hSquareTail⟩ := hSquare K hK
  refine ⟨max B C, hB.trans (le_max_left ..), fun N hN => ?_⟩
  have hN' := add_nonneg hN zero_le_one
  filter_upwards [hEnergyTail (N+1) hN', hSquareTail (N+1) hN', eventually_ge_atTop (2 : ℝ)]
    with d hEnergy hSquare hd _ v hvEnergy hvSquare
  let w := U v
  let P : Op completedHilbert := E.P (Iic (B*d))
  let Q : Op completedHilbert := F.P (Iic (C*d^(17/20 : ℝ)))
  let z := P (Q w)
  have hP : MeasurableSet (Iic (B*d)) := measurableSet_Iic
  have hQ : MeasurableSet (Iic (C*d^(17/20 : ℝ))) := measurableSet_Iic
  have hComm : Commute Q P :=
    shell_commute completedSectors (clippedSquare c.hbar) (ShellObservable.charge c.hbar)
      hQ (hP.preimage measurable_fst)
  have hzEnergy : ShiftCap c (B*d) z :=
    leakage_project E hP hP Subset.rfl (Q w)
  have hzSquare : SquareCap c (C*d^(17/20 : ℝ)) z :=
    (DFunLike.congr_fun hComm.eq (Q w)).trans
      (congrArg P (leakage_project F hQ hQ Subset.rfl w))
  have hzNorm : ‖z‖ ≤ ‖v‖ :=
    (((fromSpectral E).contract hP (Q w)).trans ((fromSpectral F).contract hQ w)).trans_eq
      (U.norm_map v)
  have hEnergyError : w - P w = E.P (Ioi (B*d)) w := by
    simpa only [compl_Iic] using shell_impulse_projection_error E hP w
  have hSquareError : w - Q w = F.P (Ioi (C*d^(17/20 : ℝ))) w := by
    simpa only [compl_Iic] using shell_impulse_projection_error F hQ w
  have hSplit : w - z = (w - P w) + P (w - Q w) := by
    rw [map_sub]
    change w - P (Q w) = _
    abel
  have hd₀ : 0 ≤ d := (by norm_num : (0 : ℝ) ≤ 2).trans hd
  refine ⟨z, hzEnergy.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hd₀),
    ShiftRows.square_cap_mono hzSquare
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hd₀ _)), hzNorm, ?_⟩
  change ‖w-z‖ ≤ d^(-N)*‖v‖
  rw [hSplit]
  calc
    _ ≤ ‖w - P w‖ + ‖w - Q w‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl ((fromSpectral E).contract hP _))
    _ ≤ d^(-(N+1))*‖v‖ + d^(-(N+1))*‖v‖ := by
      rw [hEnergyError, hSquareError]
      exact add_le_add (hEnergy v hvEnergy) (hSquare v hvSquare)
    _ ≤ _ := by
      rw [← add_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right (shift_absorb_dyad ((by norm_num : (1 : ℝ) ≤ 2).trans hd) hd)
        (norm_nonneg v)

end QG.Scalar.Dynamics.Radiation
