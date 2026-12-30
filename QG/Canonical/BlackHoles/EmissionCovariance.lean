import QG.Canonical.BlackHoles.BindingRanges

/-! Volume V · Covariance of the emission assignments. -/

namespace QG.Canonical.EmissionCovariance

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

structure Data {c : Constants} {x : Realized c} (T : Op x.H) : Prop where
  momentum : BindingRanges.MomentumMap (x := x) T
  scalar : ∀ v, T (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (T v)
  mate : ∀ v, T (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (T v)
  rotation : ∀ A : Lorentz, A.L (1, 0) = (1, 0) → ∀ v, T (x.F.boost A v) = x.F.boost A (T v)

end QG.Canonical.EmissionCovariance
