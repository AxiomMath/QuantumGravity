import QG.Scalar.Scattering.Reserves.ReserveClosed
import QG.Scalar.Scattering.Reserves.ReserveMate
import QG.Scalar.Scattering.Reserves.ReserveSupport
import QG.Scalar.Scattering.Reserves.ReserveScalarDimensions

/-! The concrete canonical four-leg reserve in each upper cell. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay CellProfiles

/-- The full four-leg lane with the normalized radial profile and the
exact, closed tensor range. -/
def fourReserve {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : Cutoff) (j : ℕ) :
    Four x M ϑ j where
  profile := fourProfile c M ϑ j
  lane := {
    range := reserveRange (n := 2) x (fourProfile c M ϑ j) (fun _ => unitShapes 4)
    closed := reserveRange_closed (n := 2) x (fourProfile c M ϑ j) (fun _ => unitShapes 4)
    exactRange := fun _ => Iff.rfl
    inCell := fun _ hv => reserveTensorRange_cell x (fourProfile c M ϑ j) hv
    realRange := fun _ hv => fourReserve_mate x M ϑ j hv
    ample := fourReserve_ample x (fourProfile c M ϑ j) }

end QG.Scalar.Scattering
