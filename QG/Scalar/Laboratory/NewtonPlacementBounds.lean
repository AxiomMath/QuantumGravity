import QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! Tests on the part of the laboratory identification prior to the
regular factor. These are on the original carrier before registration. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Witness Fields QG.Scalar.Integration

set_option autoImplicit false

/-- The two power estimates are for the ordered product, with the
inverse loss applied once. The strict square is in physical units. -/
structure NewtonPlacementBounds (c : Constants) (P : Unitary completedHilbert completedHilbert)
    (J₀ : ℝ) : Prop where
  forward : ∀ q, 0 ≤ q →
    PowerOrderOn (elementaryBoundary c).boundary.fock.energy P univ q q
  inverse : ∀ q, 0 ≤ q →
    PowerOrderOn (elementaryBoundary c).boundary.fock.energy P.symm univ (lateInverseOrder q) q
  joint : JointOrders (elementaryBoundary c).boundary.fock P
  square : ∀ v, P ((responseSquareObservable.spectral completedSectors).P
    (Iio ((J₀/2)/c.length^2)) v) =
      (responseSquareObservable.spectral completedSectors).P (Iio ((J₀/2)/c.length^2)) v

end QG.Scalar.Laboratory
