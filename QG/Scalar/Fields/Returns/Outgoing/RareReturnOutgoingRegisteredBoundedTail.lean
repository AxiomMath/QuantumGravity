import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingTailMoments

/-! The reached upper-tail estimate for the selected registered cut. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Canonical Scattering QG.Spectral QG.Witness QG.Approximation QG.Construction

variable {c : Constants}

set_option maxHeartbeats 1200000 in
/-- The full registered radial word has a rapidly decaying applied
generator defect on the reached upper tail at bounded counts. The
argument uses the actual reached pre-radial graph and the selected
radial product's end bounds on the same registration. -/
theorem rareReturn_outgoing_registered_bounded_tail
    (F : FactorFamily (elementaryBoundary c)) {P : WeightedAxes} {m : ℕ → ℕ}
    (plan : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)
    {pack : Packets (QG.Scalar.Integration.finalCut F plan o)} {collision : CollisionData}
    (radial : RadialProduct.Data pack collision (QG.Scalar.Integration.registeredFactors F plan o))
    (hEnds : radial.EndGraphBounds false) (A : Shear c) {f : Amp} (hf : Annular f)
    {B η d : ℝ} (hB : 0 ≤ B) (hη : η < 1/2) (j : ℕ) :
    let x := QG.Scalar.Integration.finalCut F plan o
    let factors := QG.Scalar.Integration.registeredFactors F plan o
    ∃ K ≥ (0 : ℝ), ∀ {L R b : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) →
      L*b^2 ≤ B → ∀ (s : ℝ) {w y ePre : x.H.E},
      x.F.energy.P (Iic (R*L^η)) w = w →
      let E := x.F.energy
      let V := (((((factors.emission.trans factors.occupied).trans factors.clockRotation.symm).trans
        factors.binding).trans factors.placement).trans factors.regular)
      let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f L b w
      let v := V (E.P (Ioi d) (x.F.free s u))
      let r := V (E.P (Ioi d) (x.F.free s y)) + ePre
      let T := E.P (Ioi (c.mass*L^(1/32 : ℝ)))
      Graph E.operator v r →
      ∃ e, Graph E.operator (factors.radial (T v)) (factors.radial (T r) + e) ∧
        ‖e‖ ≤ K*L^(-(j : ℝ))*‖w‖ := by
  intro x factors
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) o plan.registeredApproximation
  have hRadial : QG.Scalar.Integration.PowerOrderOn x.F.energy factors.radial univ 1 1 :=
    (QG.Scalar.Integration.registeredRadialProduct_power F plan o radial hEnds zero_le_one).1
  exact rareReturn_outgoing_radial_tail_of_frame_moments (η := η) (d := d)
    hFactors A completedSectors f
    (rareReturn_outgoing_capped_frame_moments (x := x) A completedSectors rfl hf hB hη) hRadial j

end QG.Scalar.Fields
