import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedAnalysisCovariance
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign

/-! Sign and rest-rotation covariance on both signed occupied joint fields. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel hiding coefficient
open QG.ScalarModel.BH hiding analyse
open QG.Canonical.ClockEntry (blockMate)
open QG.Canonical.ReleasedColumn (JointIndex Placement ReleaseIndex)

namespace QG.Scalar.Binding.OccupiedFieldActions

open MovingAttachmentRotation (restLift)
open MovingOldAnalysis (blockRead)
open OccupiedCovariance (blockRead_mate)
open OccupiedFourier (JointMeasure signedTransform signedTransform_full)
open OccupiedStopped (StoppedRows CoefficientsMeasurable lineInput)
open private joint_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

local notation "physicalMate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign

private def reflect (p : JointIndex) : JointIndex := (p.1, p.2.1, p.2.2.1, -p.2.2.2)

variable (I : QG.Canonical.BH.Inputs B) (rows : StoppedRows I) (j : ℕ)
    (hj : B.clock.s.floor ≤ j) (hr : 0 < r j)
    (hm : ∀ side, CoefficientsMeasurable I rows j hj hr side)

local notation "labels" => (Placement.labelMeasure (I.released.placement (r j)))
local notation "ν" => (Measure.prod labels (volume : Measure (ℝ × Space3)))
local notation "jointField" => (fun side v => signedTransform I j rows hj hr hm side (blockRead B.clock j v))
local notation "positiveLine" => (fun v => lineInput I rows j hj hr true (hm true) (blockRead B.clock j v))

private theorem field_mate (v : x.H.E) : ∀ᵐ p : JointIndex ∂JointMeasure I j,
    jointField false v p = physicalMate (jointField true (physicalMate v) (reflect p)) := by
  have h := OccupiedReflection.signedTransform_mate I rows j hj hr hm (blockRead B.clock j v)
  rw [← blockRead_mate B j hj v] at h
  exact h

private theorem field_of_positive (U : x.H.E → x.H.E) (P : JointIndex → JointIndex)
    (hP : MeasurePreserving P (JointMeasure I j) (JointMeasure I j))
    (hM : Function.Commute physicalMate U) (hReflect : Function.Commute reflect P)
    (hPos : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂JointMeasure I j,
      jointField true (U v) p = U (jointField true v (P p))) (side : Bool) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂JointMeasure I j, jointField side (U v) p = U (jointField side v (P p)) := by
  cases side
  · have hR : MeasurePreserving reflect (JointMeasure I j) (JointMeasure I j) :=
      joint_preserving (MeasurePreserving.id labels) (LinearIsometryEquiv.neg ℝ (E := Space3))
    filter_upwards [field_mate I rows j hj hr hm (U v),
      hR.quasiMeasurePreserving.ae (hPos (physicalMate v)),
      hP.quasiMeasurePreserving.ae (field_mate I rows j hj hr hm v)] with p hleft hpos hright
    calc
      _ = physicalMate (jointField true (physicalMate (U v)) (reflect p)) := hleft
      _ = physicalMate (jointField true (U (physicalMate v)) (reflect p)) :=
        congrArg (fun t => physicalMate (jointField true t (reflect p))) (hM v)
      _ = physicalMate (U (jointField true (physicalMate v) (P (reflect p)))) :=
        congrArg physicalMate hpos
      _ = U (physicalMate (jointField true (physicalMate v) (reflect (P p)))) := by
        rw [hM, hReflect p]
      _ = _ := congrArg U hright.symm
  · exact hPos v

/-- The signed-prompt law on the positive stopped input yields the field law on either clock sign. -/
theorem fieldSign (hrev : MeasurePreserving Front.reverse labels labels)
    (hLineSign : ∀ v : x.H.E, ∀ᵐ p : ReleaseIndex ∂ν,
      positiveLine (sign v) p = sign (positiveLine v (Front.reverse p.1, p.2)))
    (side : Bool) (v : x.H.E) : ∀ᵐ p : JointIndex ∂JointMeasure I j,
      jointField side (sign v) p = sign (jointField side v (Front.reverse p.1, p.2)) := by
  refine field_of_positive I rows j hj hr hm sign (fun p => (Front.reverse p.1, p.2))
    (joint_preserving hrev (LinearIsometryEquiv.refl ℝ Space3)) (RowSign.mate_sign x)
    (fun _ => rfl) ?_ side v
  intro u
  simpa only [signedTransform_full] using
    OccupiedFourierActions.fourier_sign I (r j) hrev (positiveLine u) (positiveLine (sign u)) (hLineSign u)

/-- The rest-rotation law on the positive stopped input yields the field law on either clock sign. -/
theorem fieldRotate
    (hLineRotate : ∀ (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E),
      ∀ᵐ p : ReleaseIndex ∂ν, positiveLine (x.F.boost A v) p =
        x.F.boost A (positiveLine v (p.1, p.2.1, (restLift A hA).momentum.symm p.2.2)))
    (side : Bool) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂JointMeasure I j,
      jointField side (x.F.boost A v) p =
        x.F.boost A (jointField side v (p.1, p.2.1, p.2.2.1, (restLift A hA).momentum.symm p.2.2.2)) := by
  let D := (restLift A hA).momentum.symm
  let P (p : JointIndex) : JointIndex := (p.1, p.2.1, p.2.2.1, D p.2.2.2)
  have hComm : Function.Commute reflect P := by
    intro p
    change (p.1, p.2.1, p.2.2.1, -D p.2.2.2) = (p.1, p.2.1, p.2.2.1, D (-p.2.2.2))
    rw [map_neg]
  refine field_of_positive I rows j hj hr hm (x.F.boost A) P
    (joint_preserving (MeasurePreserving.id labels) D) (BindingSourceMate.rotation x A hA)
    hComm ?_ side v
  intro u
  simpa only [signedTransform_full, P, D] using
    OccupiedFourierActions.fourier_rotate I (r j) A hA (positiveLine u)
      (positiveLine (x.F.boost A u)) (hLineRotate A hA u)

end QG.Scalar.Binding.OccupiedFieldActions
