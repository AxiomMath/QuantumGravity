import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedScreen

/-! Transfer positive joint covariance to the other clock sign. -/

noncomputable section

open Filter MeasureTheory QG.Recognition

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open private joint_preserving from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
open private reflect from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldActions

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)
    (A : Bool → x.H.E →L[ℂ] Carrier x μ)

local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))
local notation "mate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign

private theorem fieldReflect_preserving : MeasurePreserving reflect joint joint :=
  joint_preserving (MeasurePreserving.id μ) (LinearIsometryEquiv.neg ℝ (E := Space3))

private theorem fieldReflect_involutive (p : JointIndex) : reflect (reflect p) = p := by
  rcases p with ⟨q, d, η, P⟩
  simp only [reflect, neg_neg]

/-- Reversing clock sign reflects the total centre momentum and applies the physical mate. -/
theorem fieldOpposite
    (hMate : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A false v p = mate (A true (mate v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)))
    (side : Bool) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂joint,
      A (!side) (mate v) p = mate (A side v (p.1, p.2.1, p.2.2.1, -p.2.2.2)) := by
  cases side
  · filter_upwards [(fieldReflect_preserving μ).quasiMeasurePreserving.ae (hMate v)] with p hp
    change A false v (reflect p) = mate (A true (mate v) (reflect (reflect p))) at hp
    rw [fieldReflect_involutive] at hp
    exact (x.θ.boundary.symmetry.involutive _).symm.trans (congrArg mate hp).symm
  · simpa only [Bool.not_true, x.θ.boundary.symmetry.involutive v] using hMate (mate v)

private theorem fieldOfPositive
    (hMate : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A false v p = mate (A true (mate v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)))
    (U : x.H.E → x.H.E) (P : JointIndex → JointIndex)
    (hP : MeasurePreserving P joint joint) (hM : Function.Commute mate U)
    (hReflect : Function.Commute reflect P)
    (hPos : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint, A true (U v) p = U (A true v (P p)))
    (side : Bool) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂joint, A side (U v) p = U (A side v (P p)) := by
  cases side
  · filter_upwards [hMate (U v), (fieldReflect_preserving μ).quasiMeasurePreserving.ae (hPos (mate v)),
      hP.quasiMeasurePreserving.ae (hMate v)] with p hleft hpos hright
    calc
      _ = mate (A true (mate (U v)) (reflect p)) := hleft
      _ = mate (A true (U (mate v)) (reflect p)) :=
        congrArg (fun t => mate (A true t (reflect p))) (hM v)
      _ = mate (U (A true (mate v) (P (reflect p)))) := congrArg mate hpos
      _ = U (mate (A true (mate v) (reflect (P p)))) := by rw [hM, hReflect p]
      _ = _ := congrArg U hright.symm
  · exact hPos v

/-- The signed-label law on the positive joint field holds on either branch. -/
theorem fieldSign
    (hMate : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A false v p = mate (A true (mate v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)))
    (hrev : MeasurePreserving Front.reverse μ μ)
    (hPositive : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A true (sign v) p = sign (A true v (Front.reverse p.1, p.2)))
    (side : Bool) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂joint, A side (sign v) p = sign (A side v (Front.reverse p.1, p.2)) :=
  fieldOfPositive x μ A hMate sign (fun p => (Front.reverse p.1, p.2))
    (joint_preserving hrev (LinearIsometryEquiv.refl ℝ Space3)) (QG.Scalar.Binding.RowSign.mate_sign x)
    (fun _ => rfl) hPositive side v

/-- The rest-rotation law on the positive joint field holds on either branch. -/
theorem fieldRotate
    (hMate : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A false v p = mate (A true (mate v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)))
    (hPositive : ∀ (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E),
      ∀ᵐ p : JointIndex ∂joint,
        A true (x.F.boost L v) p =
          x.F.boost L (A true v (p.1, p.2.1, p.2.2.1, (restLift L hL).momentum.symm p.2.2.2)))
    (side : Bool) (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) :
    ∀ᵐ p : JointIndex ∂joint,
      A side (x.F.boost L v) p =
        x.F.boost L (A side v (p.1, p.2.1, p.2.2.1, (restLift L hL).momentum.symm p.2.2.2)) := by
  let D := (restLift L hL).momentum.symm
  let P (p : JointIndex) : JointIndex := (p.1, p.2.1, p.2.2.1, D p.2.2.2)
  have hComm : Function.Commute reflect P := by
    intro p
    change (p.1, p.2.1, p.2.2.1, -D p.2.2.2) = (p.1, p.2.1, p.2.2.1, D (-p.2.2.2))
    rw [map_neg]
  exact fieldOfPositive x μ A hMate (x.F.boost L) P
    (joint_preserving (MeasurePreserving.id μ) D) (QG.Scalar.Binding.BindingSourceMate.rotation x L hL)
    hComm (hPositive L hL) side v

end QG.Scalar.Integration.RegisteredClockBlocks
