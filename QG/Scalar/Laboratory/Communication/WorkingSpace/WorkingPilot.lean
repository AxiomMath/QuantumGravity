import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingLines
import QG.Scalar.Laboratory.Communication.Offers.PilotTrajectory

/-! The columnwise remainder operator commutes with the dated pilot shift. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private fock_displacement_zero from QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι}

/-- The same remainder operator on every ordinary column commutes with the
simultaneous pilot displacement at every date. -/
theorem workingSpectator_commute_datedPilot
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (D : Ordinary A) {J : Unitary x.H x.H} (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (R : Op D.rem) (y : Means ι) (u : ℝ) :
    Commute (workingSpectator D.toColumns R) (unitaryOp (x.F.D (datedPilotLabel A y u))) := by
  let W := workingSpectator D.toColumns R
  let a (i : ι) := -y i u
  have hShift (s : Finset ι) (v : x.H.E) :
      W (x.F.D (pilotMomentumLabel A s a) v) = x.F.D (pilotMomentumLabel A s a) (W v) := by
    induction s using Finset.induction_on generalizing v with
    | empty => simp only [pilotMomentumLabel, Finset.sum_empty, fock_displacement_zero]
    | insert i s hi ih =>
      simp only [pilotMomentum_insert A hi]
      have h := DFunLike.congr_fun (workingSpectator_commute_momentumLine σ S β hx D hJ R i (a i)).eq
        (x.F.D (pilotMomentumLabel A s a) v)
      change W (x.F.D (a i • A.p i) (x.F.D (pilotMomentumLabel A s a) v)) =
        x.F.D (a i • A.p i) (W (x.F.D (pilotMomentumLabel A s a) v)) at h
      rw [h, ih]
  rw [← pilotShiftAt_eq_dated A Finset.univ y u (fun i hi => (hi (Finset.mem_univ i)).elim)]
  apply ContinuousLinearMap.ext
  exact hShift Finset.univ

end QG.Scalar.Measurements.Laboratory
