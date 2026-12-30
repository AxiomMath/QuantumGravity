import QG.ScalarModel.CollisionInput

/-! Vary the two exit radii after fixing the reference collision. -/

namespace QG.Scalar.Scattering
open ScalarModel

/-- Only the ordinary and additional marked windows come from `widths`.
The charge, mixed bump, original mark and pair kernel come from `A`. -/
def withExitRadii (A widths : CollisionData) : CollisionData :=
  { A with R := widths.R, Rs := widths.Rs, decreasing := widths.decreasing }

theorem withExitRadii_pair (A widths : CollisionData) (c : Constants) (full : Bool) :
    pairKernel (withExitRadii A widths) c full = pairKernel A c full := rfl

theorem withExitRadii_original (A widths : CollisionData) (c : Constants) :
    originalMark (withExitRadii A widths) c = originalMark A c := rfl

end QG.Scalar.Scattering
