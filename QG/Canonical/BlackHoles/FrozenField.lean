import QG.Canonical.BlackHoles.OldSource

/-! The full converted incident field in the frozen chart. -/

noncomputable section

open MeasureTheory

namespace QG.Canonical.FrozenField

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}

def optical (a : Canonical.BH.Inputs B) (j : ℕ) (q : Front.Fine) (v : x.H.E) : x.H.E :=
  let P := a.released.placement (r j)
  (P.travel j).regroup (P.residual.right.pull
    ((a.released.frozen (SpatialInput.oldLabel q)).toContinuousLinearMap.comp
      a.released.incident.field.symm.toLinearIsometry.toContinuousLinearMap) v)

/-- The complementary label map stays fixed through the lift, which leaves
the age and centre variables in the same `Four` coordinate. -/
structure Chart {a : Canonical.BH.Inputs B} {s : ScalarModel.BH.IdleLaw.Setting} {hr : 0 < r s.1}
    {n m : ℕ} {frames : BH.IdleLaw.Frames s n m} {S : OldSource.Sections x frames}
    (L : OldSource.Labelled a (r s.1) hr S) (divide : Split x.H x.H x.H) where
  read : x.H.E →ₗᵢ[ℂ] Lp x.H.E 2 (a.released.placement (r s.1)).labelMeasure
  onPair : ∀ w z, read (divide.pair w z) =ᵐ[(a.released.placement (r s.1)).labelMeasure]
    fun q => L.split.pair (L.labels w q) z
  right : ∀ U : Op x.H, L.split.right.pull U = (a.released.placement (r s.1)).residual.right.pull U
  lift : Lp x.H.E 2 (volume : Measure Four) →ₗᵢ[ℂ] Lp x.H.E 2 (OldSource.measure a (r s.1))
  liftPair : ∀ g : Four → ℂ, MemLp g 2 volume → ∀ w z (v : Lp x.H.E 2 (volume : Measure Four)),
    v =ᵐ[volume] (fun p => g p • divide.pair w z) →
      lift v =ᵐ[OldSource.measure a (r s.1)] fun p => g p.2 • L.split.pair (L.labels w p.1) z
  liftRead : ∀ g : Four → ℂ, MemLp g 2 volume → ∀ u (v : Lp x.H.E 2 (volume : Measure Four)),
    v =ᵐ[volume] (fun p => g p • u) →
      lift v =ᵐ[OldSource.measure a (r s.1)] fun p => g p.2 • read u p.1

end QG.Canonical.FrozenField
