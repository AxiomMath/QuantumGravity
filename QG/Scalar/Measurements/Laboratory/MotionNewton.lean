import QG.Scalar.Measurements.Laboratory.MotionFactor
import QG.Scalar.Laboratory.NewtonPlacementBounds

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Fields Witness QG.Scalar.Integration
open Canonical.RadialDelay (UpperMesh)
open Scattering.RadialRegistration (base)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- The exchange preserves the strict response square and costs no
additional power in either direction on the ordered placement. -/
theorem motion_newton {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)
    {U : Unitary completedHilbert completedHilbert} {J₀ : ℝ} (hJ : 0 ≤ J₀)
    (h : QG.Scalar.Laboratory.NewtonPlacementBounds c U J₀)
    (square : ∀ v, QG.Scalar.Integration.SquareCap (base c) (Real.sqrt (J₀/2)) v → (Y.factor G).map v = v) :
    QG.Scalar.Laboratory.NewtonPlacementBounds c (U.trans (Y.factor G).map) J₀ := by
  let V : Unitary completedHilbert completedHilbert := (Y.factor G).map
  change QG.Scalar.Laboratory.NewtonPlacementBounds c (U.trans V) J₀
  have hMotion := Y.motion_swap G
  refine ⟨?_, ?_, h.joint.compose hMotion.growth.2.2, ?_⟩
  · intro q hq
    exact powerOrder_trans (h.forward q hq) (hMotion.powers q hq).1
  · intro q hq
    have hRaised : 0 ≤ lateInverseOrder q := by unfold lateInverseOrder; positivity
    rw [LinearIsometryEquiv.symm_trans]
    exact powerOrder_trans (hMotion.powers (lateInverseOrder q) hRaised).2 (h.inverse q hq)
  · intro v
    rw [LinearIsometryEquiv.trans_apply, h.square v]
    exact square _ (QG.Scalar.Integration.SquareCap.spectral (x := base c) completedSectors rfl hJ v)

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
