import QG.Scalar.Fields.Flight.Instruments.FlightPilotLevel
import QG.Scalar.Fields.Flight.Instruments.FlightIdleRun
import QG.Scalar.Fields.Flight.Instruments.FlightCompareRun
import QG.Scalar.Measurements.Stations.Writing.StationJointProduct

/-! Comparison of a physical relative pilot with an idle-lifted reference solution. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Recognition Witness Canonical.Stations
open QG.Scalar.Measurements.Stations (StationSolution stationPrefixIdleLift)
open QG.Scalar.Laboratory.NativePilotAdmission (firstPilotIndex firstPilot_hamiltonian)
open QG.Scalar.Laboratory.NativePilotStrong (switchTrace_continuousOn)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Retain the entire spectator when dividing the physical pilot by index zero. -/
def flightPilotRun {c : Constants} {x : Realized c} {w : Field x} {l : ℝ} (z : Label)
    (A : Arm w l) (j : Fin A.P) {K Y : Hilbert} (J : Split x.H K Y) (s : ℝ) : Unitary Y Y :=
  stationPrefixIdleLift J (flightPilotLevel z A j s)

/-- A residual bound along the lifted reference orbit controls the difference
at every stop, including both endpoints. -/
theorem flight_pilot_compare {c : Constants} {x : Realized c} {w : Field x} {l : ℝ}
    (hl : 0 < l) (z : Label) (A : Arm w l)
    (h : ∀ j, SwitchTrace (A.H j) (l*A.start) (l*A.stop)) (j : Fin A.P)
    {K Y : Hilbert} (J : Split x.H K Y)
    (G : ℝ → Op x.H) (V : ℝ → Unitary x.H x.H) (hv : StationSolution G A.start V)
    (hb : ∃ B ≥ (0:ℝ), ∀ s ∈ Ioo A.start A.stop, ‖G s‖ ≤ B)
    {M : ℝ} (v : Y.E) :
    let W := fun s => stationPrefixIdleLift J (V s)
    let X := fun s => pullOp ((entrance w z l).trans (x.wait (l*s)))
      (A.cut s * A.generator s * A.cut s)
    let H := fun s => (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) • X s
    (∀ s ∈ Ioo A.start A.stop, ‖J.left.pull (H s) (W s v) - J.left.pull (G s) (W s v)‖ ≤ M) →
      ∀ s ∈ Icc A.start A.stop,
        ‖flightPilotRun z A j J s v - W s v‖ ≤ M * (s-A.start) := by
  intro W X H hResidual
  let E (s : ℝ) := (entrance w z l).trans (x.wait (l*s))
  let U (s : ℝ) := ((E A.start).trans (A.U j (l*s))).trans
    ((E A.start).trans (A.U (firstPilotIndex A) (l*s))).symm
  let D (t : ℝ) := A.H j t - A.H (firstPilotIndex A) t
  let k := -Complex.I/c.hbar * (l : ℂ)
  have hDrive (s : ℝ) : H s = k • pullOp (E s) (D (l*s)) := by
    have hcoef :
        k * ((-c.hbar/l * Real.sqrt j.val * A.h s : ℝ) : ℂ) =
          Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ) := by
      dsimp only [k]
      push_cast
      field_simp [ne_of_gt c.quantum, ne_of_gt hl]
    have ht : l*s/l = s := mul_div_cancel_left₀ s hl.ne'
    apply ContinuousLinearMap.ext
    intro u
    change (Complex.I * ((Real.sqrt j.val * A.h s : ℝ) : ℂ)) •
        (E s).symm ((A.cut s * A.generator s * A.cut s) (E s u)) =
      k • (E s).symm (D (l*s) (E s u))
    dsimp only [D]
    rw [sub_apply, (A.force j (l*s)).1, firstPilot_hamiltonian, ht,
      add_apply, add_sub_cancel_left, smul_apply, ← Complex.coe_smul, map_smul, smul_smul, hcoef]
  have hD : ContinuousOn D (Icc (l*A.start) (l*A.stop)) :=
    (switchTrace_continuousOn (h j)).sub (switchTrace_continuousOn (h (firstPilotIndex A)))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hD.norm
  have hPull (s : ℝ) : ‖pullOp (E s) (D (l*s))‖ ≤ ‖D (l*s)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(E s).symm (D (l*s) (E s u))‖ ≤ ‖D (l*s)‖ * ‖u‖
    simpa only [LinearIsometryEquiv.norm_map] using (D (l*s)).le_opNorm (E s u)
  have hH (s : ℝ) (hs : s ∈ Ioo A.start A.stop) : ‖H s‖ ≤ ‖k‖ * max C 0 := by
    have ht : l*s ∈ Icc (l*A.start) (l*A.stop) :=
      ⟨mul_le_mul_of_nonneg_left hs.1.le hl.le, mul_le_mul_of_nonneg_left hs.2.le hl.le⟩
    rw [hDrive, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((hPull s).trans ((hC ⟨l*s, ht, rfl⟩).trans (le_max_left C 0))) (norm_nonneg k)
  have hRun :
      (∀ v, U A.start v = v) ∧
        (∀ v, ContinuousOn (fun s => U s v) (Icc A.start A.stop)) ∧
        ∀ s ∈ Ioo A.start A.stop, ∀ v,
          HasDerivAt (fun t => U t v) (H s (U s v)) s :=
    flight_pilot_run hl z A h j
  obtain ⟨hu₀, hu, hd⟩ := flight_idle_run J U H
    (mul_nonneg (norm_nonneg k) (le_max_right C 0)) hH hRun.1 hRun.2.1 hRun.2.2
  obtain ⟨B, hB, hBound⟩ := hb
  obtain ⟨hw₀, hw, he⟩ := flight_idle_run J V G hB hBound hv.1
    (fun u => (show Differentiable ℝ (fun s => V s u) from
      fun s => (hv.2 s u).differentiableAt).continuous.continuousOn)
    (fun s _ => hv.2 s)
  exact flight_compare_run (flightPilotRun z A j J) W (fun s => J.left.pull (H s))
    (fun s => J.left.pull (G s)) A.forward.le hu₀ hw₀ hu hw hd he v hResidual

end QG.Scalar.Fields
