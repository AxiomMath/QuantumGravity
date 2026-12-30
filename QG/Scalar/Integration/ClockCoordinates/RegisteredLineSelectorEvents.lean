import QG.Scalar.Integration.ClockLines.RegisteredLineCutEvents
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSelectorPhase
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSelectorMate
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSelectorRotation
import QG.Scalar.Scattering.Transport.FieldGuardInverse
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! The actual selector, with its own frame law, commutes with
all four radial actions at every measurable set. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Scattering
open private Scattering.fieldGuard_graph_finiteCount from QG.Scalar.Scattering.Transport.FieldGuardInverse
open private Scattering.spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

theorem lineSelector_events {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (M : RadialMotion) (E : Set ℝ) (hE : MeasurableSet E) :
    Function.Commute (g.M.P E) (M.act x) := by
  let Q (N : ℕ) := x.F.number.P (Iic (N : ℝ))
  have proj (N : ℕ) : IsStarProjection (Q N) :=
    ⟨(x.F.number.inter _ _ measurableSet_Iic measurableSet_Iic).symm.trans
      (congrArg x.F.number.P (inter_self _)), x.F.number.symm _ measurableSet_Iic⟩
  refine lineCut_events g.M g.separated.1 M Q proj
    (Scattering.spectrum_Iic_tendsto x.F.number)
    (fun N _ h => Scattering.fieldGuard_graph_finiteCount g (N := N) h)
    (fun _ => M.number_commute measurableSet_Iic) ?_ E hE
  intro N v hv
  cases M with
  | sign => exact lineSelector_sign_mean g N v hv
  | spatial Y => exact lineSelector_spatial_mean g Y N v hv
  | mate => exact lineSelector_mate_mean g N v hv
  | rotate A hA => exact lineSelector_rotation_mean g A hA N v hv

end QG.Scalar.Integration.RegisteredClockBlocks
