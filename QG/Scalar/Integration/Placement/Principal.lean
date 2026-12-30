import QG.Witness.Orders
import QG.Boson.Supply

/-! Volume V. Choose the original four factors before adding the late maps. The end
identification stays fixed through both extensions. -/

noncomputable section
namespace QG.Scalar.Integration
open ScalarModel Witness Boson

structure PrincipalFactors (c : Constants) where
  particle : FactorMap (elementaryBoundary c)
  radial : FactorMap (elementaryBoundary c)
  regular : FactorMap (elementaryBoundary c)
  placement : FactorMap (elementaryBoundary c)

namespace PrincipalFactors
variable {c : Constants} (P : PrincipalFactors c)

def spectral := P.particle.inverse.trans P.radial
def field := (P.placement.trans P.regular).trans P.particle
def maps : Identification completedHilbert := ⟨P.field.map, P.spectral.map⟩

theorem laws : MapLaws (elementaryBoundary c) P.maps :=
  P.field.laws P.spectral

/-- Later constructions add four maps to the pre-encoding prescription. -/
def extend (binding clockRotation occupied emission : FactorMap (elementaryBoundary c)) :
    FactorFamily (elementaryBoundary c) where
  particle := P.particle
  radial := P.radial
  regular := P.regular
  placement := P.placement
  binding := binding
  clockRotation := clockRotation
  occupied := occupied
  emission := emission

variable (binding clockRotation occupied emission : FactorMap (elementaryBoundary c))

theorem extend_spectral :
    (P.extend binding clockRotation occupied emission).spectral.map = P.maps.spectral :=
  rfl

theorem extend_stopped (v : completedHilbert.E) :
    (P.extend binding clockRotation occupied emission).stopped.map v =
      P.maps.field (binding.map (occupied.map v)) :=
  rfl

theorem extend_final (v : completedHilbert.E) :
    (P.extend binding clockRotation occupied emission).finalMap.map v =
      P.maps.field (binding.map (clockRotation.map.symm (occupied.map (emission.map v)))) :=
  rfl

end PrincipalFactors
end QG.Scalar.Integration
