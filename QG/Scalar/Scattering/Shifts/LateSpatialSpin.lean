import QG.Scalar.Scattering.Shifts.LateSpatialGeometry

/-! Three null screen changes and the intervening shortest rotation
at the physical incoming and outgoing legs. -/

noncomputable section

namespace QG.Scalar.Scattering.LateSpatialZone
open ScalarModel Canonical.HardShift

theorem spin_local (c : Constants) (j : Fin 2) (a : Axis) :
    LateLocal (region c) (fun _ z => lateSpatialSpin z.2.1 z.2.2 j a) := by
  have hi := in_total c
  have hS : LateFloor (region c) (fun _ z => invariantMass (total z.2.2)) :=
    floor c fun _ _ h => h.pairMass
  have hs : LateFloor (region c) (fun _ z => (total z.2.2).1) :=
    floor c fun _ _ h => h.pairEnergy
  have hQ : LateFloor (region c) (fun _ z => invariantMass (recoil z.2.1)) :=
    floor c fun _ _ h => h.recoilMass
  have hq : LateFloor (region c) (fun _ z => (recoil z.2.1).1) :=
    floor c fun _ _ h => h.recoilEnergy
  have avoid := hi.boost hs hS (hi.rest_leg hS (axis_local c) j)
  have atRest := (hi.fst.pair hi.snd.neg).screen hs (LateLocal.reverse_floor hS) avoid
    (floor c fun _ _ h => h.initial j) (LateLocal.const (ScalarModel.axis a))
  have rotated := (axis_local c).rotate (direction_local c) (floor c fun _ _ h => h.rotation) atRest
  have joint := (recoil_local c).rest_leg hQ (direction_local c) j
  have middle := (recoil_local c).screen hq hQ joint (floor c fun _ _ h => h.middle j) rotated
  exact (out_total c).screen (floor c fun _ _ h => h.energy) (floor c fun _ _ h => h.mass)
    ((recoil_local c).boost hq hQ joint) (floor c fun _ _ h => h.final j) middle

theorem spin_entry_local (c : Constants) (j : Fin 2) (a b : Component) :
    LateLocal (region c) (fun _ z => lateSpatialSpinEntry z.2.1 z.2.2 j a b) := by
  rcases a with ⟨a₁,a₂⟩ | a <;> rcases b with ⟨b₁,b₂⟩ | b
  · exact ((spin_local c j a₁).coord b₁).mul ((spin_local c j a₂).coord b₂)
  · exact LateLocal.const 0
  · exact LateLocal.const 0
  · exact LateLocal.const 1

end QG.Scalar.Scattering.LateSpatialZone
