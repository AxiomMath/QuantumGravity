import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadTest

/-! The pointwise Newton residual from the full trial dyads. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering Canonical QG.Spectral Fields
open Canonical.CellRegion (scale)
open private near_rows_self from QG.Scalar.Fields.Newton.Profiles.NewtonNearRows
open private newton_rows_residual from QG.Scalar.Laboratory.Newton.Flow.NewtonDyadTest

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x} (R : RadialProduct.Data pack collision F)
    {a ζ : ℝ} {C : ℕ → Op x.H}
    {A : CellRegion.Data x R.d.windows R.V.blocks.a R.V.blocks.trialPower}
    {D : TrialShellBounds x.F.energy C a ζ}
    (T : QG.Scalar.Integration.RegisteredShellFineTrial (d := R.d) (V := R.V) A D)
    (S : Sectors x.H)

set_option maxHeartbeats 1600000 in
/-- Pointwise tests on the full trial rows supply the fitted graph and
centred residual. The free part of the fluctuation has real power form. -/
theorem newton_full_dyad_residual (hFree : x.F = S.fock c.hbar) (hFlat : R.upper.fit.flat = T.joint)
    (hC : ∀ j, C j * A.active = C j)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (Real.sqrt (scale j)))
    (weight : NewtonWeight := .energy) :
    NewtonDyadResidual c S R.upper.fit.flat R.pulse.apply a C weight :=
  newton_rows_residual R T S hFree hFlat hC hSpatial hζ hTransfer C
    (fun hP hc => near_rows_self S D hFree hP hc) weight

end QG.Scalar.Laboratory
