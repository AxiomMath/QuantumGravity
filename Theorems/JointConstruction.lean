import QG.Scalar.Measurements.Stations.Theorem10

namespace QG.Theorems

open ScalarModel

/-- Theorems 3–10 on one scalar realization for each positive pair G, ℏ. The field, factor
assignment, background and tangent map are shared. Both scattering tests hold, and the
surveyed network also witnesses the boundary conclusion. -/
theorem threeToTen (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x) (e : Canonical.Background x)
      (S : History → Tangent),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Canonical.EinsteinLimit w e S ∧ Canonical.Radiation w e ∧
      Canonical.RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
      Canonical.ScatteringWith true w f ∧ Canonical.RadialGroup.RadialEnds f ∧
      Canonical.ExtraRotation.Principal f ∧ Canonical.Laboratory w ∧ MeasuredG w c.G ∧
      Canonical.signedTensor w ∧ Canonical.Entanglement w c.G ∧ Canonical.AreaSlope w e c.G ∧
      Canonical.Boundary w e S ∧ Canonical.Pilot w e S :=
  Scalar.Measurements.Stations.theorems_three_to_ten c

end QG.Theorems
