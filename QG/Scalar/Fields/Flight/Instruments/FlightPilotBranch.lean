import QG.Scalar.Fields.Flight.Instruments.FlightPilotLevel
import QG.Scalar.Measurements.Survey.Estimation.PilotOrdinary

/-! Extract the shared index-zero phase from the physical Fourier readout. -/

noncomputable section

open Set
open scoped Interval

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Laboratory.NativePilotAdmission (firstPilotIndex firstPilot_propagator)
open QG.Scalar.Measurements.Stations (pilotOrdinaryBranch)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Every physical readout branch has the same unit phase when expressed
using the relative levels in the common entrance picture. -/
theorem flight_pilot_branch {c : Constants} {x : Realized c} {w : Field x}
    {l : ℝ} (hl : 0 < l) (z : Label) (A : Arm w l) :
    let E := fun s => (entrance w z l).trans (x.wait (l*s))
    let U := fun j => flightPilotLevel z A j A.stop
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ m : ℕ,
      A.branch m * unitaryOp (E A.start) =
        φ • (unitaryOp (E A.stop) * pilotOrdinaryBranch A U m) := by
  intro E U
  let θ := -(c.hbar⁻¹ * ∫ t in l*A.start..l*A.stop, A.offset t)
  let φ := cis θ
  have hPhase : ‖φ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have ht : l*A.stop ∈ Icc (l*A.start) (l*A.stop) :=
    ⟨mul_le_mul_of_nonneg_left A.forward.le hl.le, le_rfl⟩
  have hFree (v : x.H.E) :
      x.wait (l*A.stop-l*A.start) (E A.start v) = E A.stop v := by
    change x.D.S.act (.wait (l*A.stop-l*A.start))
        (x.D.S.act (.wait (l*A.start)) (entrance w z l v)) =
      x.D.S.act (.wait (l*A.stop)) (entrance w z l v)
    rw [x.D.S.wait_add, sub_add_cancel]
  have hFirst (v : x.H.E) :
      A.U (firstPilotIndex A) (l*A.stop) (E A.start v) = φ • E A.stop v := by
    rw [firstPilot_propagator A hl ht, hFree]
  have hLevel (j : Fin A.P) (v : x.H.E) :
      A.U j (l*A.stop) (E A.start v) = φ • E A.stop (U j v) := by
    rw [← hFirst]
    exact (((E A.start).trans (A.U (firstPilotIndex A) (l*A.stop))).apply_symm_apply _).symm
  refine ⟨φ, hPhase, fun m => ?_⟩
  by_cases hm : m < A.P
  · apply ContinuousLinearMap.ext
    intro v
    simp only [Arm.branch, pilotOrdinaryBranch, ite_eq_left hm, mul_apply_eq_comp, sum_apply,
      smul_apply, map_sum, map_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let η : ℂ := (A.weights j / Real.sqrt A.P : ℝ) * cis (-2*Real.pi*m*j.val/A.P)
    change η • A.U j (l*A.stop) (E A.start v) = φ • (η • E A.stop (U j v))
    rw [hLevel, smul_comm η φ]
  · simp only [Arm.branch, pilotOrdinaryBranch, ite_eq_right hm, zero_mul, mul_zero, smul_zero]

end QG.Scalar.Fields
