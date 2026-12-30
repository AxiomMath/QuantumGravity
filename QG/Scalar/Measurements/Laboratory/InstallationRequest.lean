import QG.Scalar.Measurements.Laboratory.Announcement
import QG.Scalar.Measurements.Laboratory.OrdinaryLabels
import QG.Scalar.Measurements.Laboratory.SelectedLists
import QG.Scalar.Laboratory.Communication.Controllers.SpatialInteraction
import QG.Scalar.Laboratory.Communication.Controllers.InteractionMate

/-! The hypotheses of the spectral placement in `sp:III:prior-install`. All four symmetries
hold before compression. The compact families are already on the forty-particle multiplier.
-/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {j k : ℕ} {ha : Assigned x f} {A : StageDesign w k} {b : Budget k} {C : ℝ}

/-- In addition to the self-adjoint norm bound and compactness
stored in Request, the kernel is equivariant on the full space. -/
structure Request.Equivariant (R : Request x.H j) (D : Labels x j) : Prop where
  translations : ∀ a, Commute R.kernel (shiftOrigin x 1 a)
  rotations : ∀ A : Lorentz, A.L (1,0) = (1,0) → Commute R.kernel (unitaryOp (x.F.boost A))
  parity : Commute R.kernel (unitaryOp x.θ.boundary.symmetry.sign)
  reversal : ∀ v, R.kernel (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (R.kernel v)
  selected : ∀ z ∈ R.lists, ∀ i, D.U (z i) = z i

theorem flightRequest_equivariant (D : Labels x j) (hj : 2 ≤ j) (E : Envelopes)
    (d : Op x.H) (hs : IsSelfAdjoint d) (hd : ‖d‖ ≤ physicalS j)
    (hSign : ∀ v, d (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (d v))
    (hMate : ∀ v, d (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (d v))
    {I : Type} [Finite I] (τ : I → State x.H) {V : Set (Op x.H)} (hV : IsCompact V) :
    (flightRequest D hj E d hs hd τ hV).Equivariant D := by
  refine ⟨fun a => ?_, fun L hL => ?_, ?_, interaction_mate D hj d hMate,
    flightRequest_selected D hj E d hs hd τ hV⟩
  · exact ContinuousLinearMap.ext fun v => interaction_translation D hj d ((1*c.length) • a) v
  · exact ContinuousLinearMap.ext fun v => interaction_rotation D hj d L hL v
  · exact ContinuousLinearMap.ext fun v => interaction_sign D hj d hSign v

namespace PreparedStage

variable (D : PreparedStage ha A b j C)

theorem equivariant (labels : Labels x j) : (D.request labels).Equivariant labels := by
  let _ : Finite Canonical.Timing.Preset := Fields.preset_finite
  have hs := ScaledBank.conjugateRows_bank A.E.B (PresetScale.unit_fock A.E)
    D.E.hS A.K.bank A.K.conjugate
  exact flightRequest_equivariant labels D.ready.1 b.packet _ hs.1 D.drive hs.2.2.1 hs.2.1
    (A.K.scaledPulse A.encoding j) D.E.ordinaryRows_compact

def announced : Request x.H j := D.request (ordinaryLabels x j)

theorem announced_equivariant : D.announced.Equivariant (ordinaryLabels x j) :=
  D.equivariant _

end PreparedStage

end QG.Scalar.Measurements.Laboratory
