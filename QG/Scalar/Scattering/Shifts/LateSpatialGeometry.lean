import QG.Scalar.Scattering.LateTime.Angles.LateLocalBoost
import QG.Scalar.Scattering.Shifts.LateSpatialZone

/-! Local bounds shared by the mask, angular density, spin and soft factors. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.LateSpatialZone
open ScalarModel Canonical.HardShift

abbrev region (c : Constants) (η : ℝ) : Set LateSpatialArgs := {z | LateSpatialZone c η z}

variable (c : Constants)

theorem floor {f : ℝ → LateSpatialArgs → ℝ}
    (h : ∀ η z, LateSpatialZone c η z → η^18 ≤ f η z) : LateFloor (region c) f :=
  ⟨18,Eventually.of_forall h⟩

theorem args : LateLocal (region c) (fun _ z => z) :=
  LateLocal.input (M := c.mass) fun _ _ h => h.size

theorem out_total : LateLocal (region c) (fun _ z => total z.2.1) :=
  (args c).snd.fst.total_momenta

theorem in_total : LateLocal (region c) (fun _ z => total z.2.2) :=
  (args c).snd.snd.total_momenta

theorem outgoing_rest {v : ℝ → LateSpatialArgs → Four} (hv : LateLocal (region c) v) :
    LateLocal (region c) (fun η z => rest (total z.2.1) (v η z)) :=
  (out_total c).rest_frame (floor c fun _ _ h => h.energy) (floor c fun _ _ h => h.mass) hv

theorem recoil_local : LateLocal (region c) (fun _ z => recoil z.2.1) :=
  outgoing_rest c ((out_total c).sub ((args c).snd.fst.leg 2).null)

theorem axis_local : LateLocal (region c) (fun _ z => lateSpatialAxis z.2.2) :=
  ((in_total c).rest_frame (floor c fun _ _ h => h.pairEnergy) (floor c fun _ _ h => h.pairMass)
    ((args c).snd.snd.leg 0).null).snd.unit (floor c fun _ _ h => h.axis)

theorem direction_local : LateLocal (region c) (fun _ z => Canonical.HardShift.direction z.2.1) :=
  ((recoil_local c).rest_frame (floor c fun _ _ h => h.recoilEnergy)
    (floor c fun _ _ h => h.recoilMass)
    (outgoing_rest c ((args c).snd.fst.leg 0).null)).snd.unit (floor c fun _ _ h => h.direction)

theorem nominal_local (i : Fin 2) :
    LateLocal (region c) (fun _ z => Canonical.HardShift.nominal z.2.1 i) :=
  (out_total c).boost (floor c fun _ _ h => h.energy) (floor c fun _ _ h => h.mass)
    ((out_total c).rest_leg (floor c fun _ _ h => h.mass) (direction_local c) i)

theorem mark_local : LateLocal (region c) (fun _ z => unitDirection (z.2.1 2)) :=
  ((args c).snd.fst.leg 2).unit (floor c fun _ _ h => h.outgoing 2)

theorem cone_local : LateLocal (region c) (fun _ z => lateSpatialCone z.2.1) :=
  (LateLocal.const 1).sub (((direction_local c).inner
    ((outgoing_rest c ((args c).snd.fst.leg 2).null).snd.unit (floor c fun _ _ h => h.mark))).pow 2)

end QG.Scalar.Scattering.LateSpatialZone
