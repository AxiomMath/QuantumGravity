import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellOuterColumns
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellImpulseProjection

/-! Reconstructing a filling column by projecting the actual inner probe output. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private impulseOutside_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private impulseActiveWeight impulseActiveWeight_measurable
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private impulse_shell_projection_norm from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseShell

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The total-energy projection of the probe output yields a filling
column while retaining the exterior cap and the outer maximum-TT events. -/
theorem probeInner_filling {c : Constants} {C d θ α β H ε : ℝ}
    {f : Amp} (hloc : ProbeLocal c f (probeBand c C d α β)) :
    let U := (lateShear c).W completedSectors whiteBasis f
    let E := (completedSectors.fock c.hbar).energy
    (∀ v, ShiftOuterTT c H v (U v)) →
    (∀ v, E.P (Icc (c.mass*(d/(2*C))) (c.mass*(2*C*d))) v = v →
      ∃ y, E.P (Icc (c.mass*(d/(4*C))) (c.mass*(4*C*d))) y = y ∧ ‖U v-y‖ ≤ ε*‖v‖) →
    ShiftOuterStep c H U (2*ε)
      (ShiftOuterFilling c (2*C) C d 0 θ α β) (ShiftOuterFilling c (4*C) C d 0 θ α β) := by
  intro U E hTT hApprox v hv
  let I := Icc (d^(-α)/C) (C*d^(-β))
  let Iin := Icc (c.mass*(d/(2*C))) (c.mass*(2*C*d))
  let Iout := Icc (c.mass*(d/(4*C))) (c.mass*(4*C*d))
  let P := E.P Iout
  let w := U v
  have hContract (u : completedHilbert.E) : ‖P u‖ ≤ ‖u‖ :=
    impulse_shell_projection_norm E (J := Iout) measurableSet_Icc u
  have hI : MeasurableSet I := measurableSet_Icc
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hvIn : E.P Iin v = v := by
    apply (shell_impulse_mask_fixed (x := base c) completedSectors rfl (E.P Iin)
      (fun _ k => c.mass * Body.energy c k ∈ Iin) v
      (shell_impulse_total_mask (x := base c) (D := Iin) measurableSet_Icc v)).mpr
    intro n
    refine (hv n).mono fun k hk σ hσ => ?_
    have hWindow := (hk σ hσ).1
    simp only [sub_zero, add_zero, Real.rpow_one] at hWindow
    exact ⟨mul_le_mul_of_nonneg_left hWindow.1 hm.le,
      mul_le_mul_of_nonneg_left hWindow.2 hm.le⟩
  obtain ⟨z, hz, hNear⟩ := hApprox v hvIn
  have hPz : P z = z := hz
  have hZsub : z - P w = P (z - w) := by rw [map_sub, hPz]
  have hvOutside : Supported (base c) v (fun _ k _ =>
      (responseBandSums c I k).1 ≤ d^(1-θ)) :=
    fun n => (hv n).mono fun _ hk σ hσ => (hk σ hσ).2
  have hCap := (impulseOutside_cap_iff (x := base c) completedSectors rfl hI (d^(1-θ)) v).mpr hvOutside
  have hWeight (k : Space3) (hk : k ∈ probeBand c C d α β) :
      impulseActiveWeight c.hbar {q | frequency c q ∉ I} k = 0 :=
    indicator_of_notMem (fun h : frequency c k ∉ I => h hk) _
  have hComm := hloc.project (probeBand_measurable c C d α β)
    (impulseActiveWeight_measurable c.hbar (impulseOutside_measurable c hI)) hWeight
    1 (measurableSet_Iic (a := c.mass*d^(1-θ))) v
  rw [one_smul] at hComm
  let Q := (impulseOutsideEnergy completedSectors c hI).P (Iic (c.mass*d^(1-θ)))
  have hwCap : Q w = w := by
    change Q w = U (Q v) at hComm
    rw [show Q v = v from hCap] at hComm
    exact hComm
  have hwOutside := (impulseOutside_cap_iff (x := base c) completedSectors rfl hI (d^(1-θ)) w).mp hwCap
  have hMask := shell_impulse_total_mask (x := base c) (D := Iout) measurableSet_Icc w
  refine ⟨P w, (hContract w).trans_eq (U.norm_map v), ?_, ?_, ?_⟩
  · change ‖w-P w‖ ≤ _
    calc
      _ ≤ ‖w-z‖ + ‖z-P w‖ := norm_sub_le_norm_sub_add_norm_sub w z (P w)
      _ = ‖w-z‖ + ‖P (z-w)‖ := by rw [hZsub]
      _ ≤ ‖w-z‖ + ‖z-w‖ := add_le_add le_rfl (hContract (z-w))
      _ = ‖w-z‖ + ‖w-z‖ := by rw [norm_sub_rev z w]
      _ ≤ ε*‖v‖ + ε*‖v‖ := add_le_add hNear hNear
      _ = _ := by ring
  · intro n
    have hSupp := shell_impulse_mask_support (x := base c) P
      (fun _ k => c.mass * Body.energy c k ∈ Iout) w hMask hwOutside
    refine (hSupp n).mono fun k hk σ hσ => ?_
    obtain ⟨hOutside, hBand⟩ := hk σ hσ
    have hTotal : Body.energy c k ∈ Icc (d/(4*C)) (4*C*d) :=
      ⟨(mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hBand).1,
        (mul_le_mul_iff_right₀ hm).mp (mem_Icc.mp hBand).2⟩
    exact ⟨by simpa only [sub_zero, add_zero, Real.rpow_one] using hTotal, hOutside⟩
  · intro T hT hAbove p hvTT n
    have hSupp := shell_impulse_mask_support (x := base c) P
      (fun _ k => c.mass * Body.energy c k ∈ Iout) w hMask (hTT v hT hAbove p hvTT)
    exact (hSupp n).mono fun _ hk σ hσ => (hk σ hσ).1

end QG.Scalar.Dynamics.Radiation
