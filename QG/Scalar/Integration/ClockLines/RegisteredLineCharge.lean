import QG.Scalar.Integration.ClockLines.RegisteredLineSigns
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldMomentum
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedRecoilCharacter

/-! The positive joint momentum law determines the charge on both signs. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (JointIndex)
open QG.Scalar.Binding.OccupiedScreen (Carrier)
open QG.Scalar.Binding.OccupiedActions (momentumPreimage momentumPreimage_measurable)
open QG.Scalar.Binding.OccupiedRecoilCharacter (MomentumLaw)
open private reverseMomentum translated_reverse charge_mate right_cut_mate from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldMomentum
open private reflect from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFieldActions
open private fieldReflect_preserving from QG.Scalar.Integration.ClockLines.RegisteredLineSigns
open private shifted_measurable from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentMomentum

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine) (R : Split x.H x.H x.H)
    (A : Bool → x.H.E →L[ℂ] Carrier x μ)

local notation "joint" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))
local notation "mate" => x.θ.boundary.symmetry.mate

/-- The full physical momentum law transfers from the positive branch to either sign. -/
theorem fieldMomentum
    (hMate : ∀ v : x.H.E, ∀ᵐ p : JointIndex ∂joint,
      A false v p = mate (A true (mate v) (p.1, p.2.1, p.2.2.1, -p.2.2.2)))
    (pairMate : ∀ u t, mate (R.pair u t) = R.pair (mate u) (mate t))
    (hPositive : MomentumLaw x R (A true)) (side : Bool) : MomentumLaw x R (A side) := by
  intro U hU v
  cases side
  · have hU' : MeasurableSet (reverseMomentum U) := measurable_neg hU
    filter_upwards [hMate (x.F.charge.P (Prod.snd ⁻¹' U) v),
      (fieldReflect_preserving μ).quasiMeasurePreserving.ae (hPositive (reverseMomentum U) hU' (mate v)),
      hMate v] with p hleft hpos hright
    let E := (-p.2.2.2 + ·) ⁻¹' momentumPreimage c (reverseMomentum U)
    let Q := R.right.pull (QG.Scalar.Binding.RowMomentum.cut x E)
    let Q' := R.right.pull (QG.Scalar.Binding.RowMomentum.cut x ((p.2.2.2 + ·) ⁻¹' momentumPreimage c U))
    let y := A true (mate v) (reflect p)
    have hE : MeasurableSet E := shifted_measurable _ (momentumPreimage_measurable (c := c) hU')
    have hcut : mate (Q y) = Q' (mate y) := by
      have h := right_cut_mate R pairMate hE y
      rw [show reverseMomentum E = (p.2.2.2 + ·) ⁻¹' momentumPreimage c U from
        translated_reverse c p.2.2.2 U] at h
      exact h
    calc
      _ = mate (A true (mate (x.F.charge.P (Prod.snd ⁻¹' U) v)) (reflect p)) := hleft
      _ = mate (A true (x.F.charge.P (Prod.snd ⁻¹' reverseMomentum U) (mate v)) (reflect p)) :=
        congrArg (fun t => mate (A true t (reflect p))) (charge_mate hU v)
      _ = mate (Q y) := congrArg mate hpos
      _ = Q' (mate y) := hcut
      _ = _ := congrArg Q' hright.symm
  · exact hPositive U hU v

end QG.Scalar.Integration.RegisteredClockBlocks
