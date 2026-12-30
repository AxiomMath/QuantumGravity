import QG.Scalar.Scattering.Trees.Expansion.FastTreeGeometry

/-! The three pairings of external species and the two possible
locations of the join when a pair is mixed. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

namespace FastTreeLayout

/-- Two incident scalars make the first parent, then two successive
tensor splittings produce the three output legs. -/
def paired : FastTreeLayout :=
  ⟨![false,true,false,false,true,true,true], ![2,3], ![4,5,6],
    ⟨2,3,0⟩, ⟨4,5,1⟩, ⟨1,6,0⟩⟩

/-- A scalar and an emitted tensor in the first pair. The second
pair consists of two outgoing tensors. The join is either at the
mixed end or in the middle. -/
def mixed (outer : Bool) : FastTreeLayout :=
  ⟨![outer,true,false,true,true,true,false], ![2,6], ![3,4,5],
    if outer then ⟨2,0,3⟩ else ⟨3,0,2⟩, ⟨4,5,1⟩,
    if outer then ⟨1,0,6⟩ else ⟨0,6,1⟩⟩

/-- Each external pair contains an incident scalar and an outgoing
tensor. The third tensor is in the middle. -/
def crossed (outer : Bool) : FastTreeLayout :=
  ⟨![outer,false,false,true,false,true,true], ![2,4], ![3,5,6],
    if outer then ⟨2,0,3⟩ else ⟨3,0,2⟩, ⟨5,1,4⟩,
    if outer then ⟨6,0,1⟩ else ⟨0,1,6⟩⟩

theorem paired_fits (s : Spins 7) : paired.Fits s := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,?_⟩,
    ⟨by decide,by decide,by decide,by decide,?_⟩,
    ⟨fun _ => by decide,fun _ => by decide⟩,⟨fun _ => by decide,fun _ => by decide⟩⟩
  all_goals intro k; simp [paired,FastTreeFork.pair,fastTreeMomentum,fastTreeLeg_apply] <;> abel

theorem mixed_fits (outer : Bool) {s : Spins 7} (h : s 0 = sc) : (mixed outer).Fits s := by
  cases outer <;>
    refine ⟨by decide,⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨fun _ => by decide,fun e => (e h).elim⟩,⟨fun _ => by decide,fun _ => by decide⟩⟩
  all_goals intro k; simp [mixed,FastTreeFork.pair,fastTreeMomentum,fastTreeLeg_apply] <;> abel

theorem crossed_fits (outer : Bool) {s : Spins 7} (h : s 0 = sc) (h' : s 1 = sc) :
    (crossed outer).Fits s := by
  cases outer <;>
    refine ⟨by decide,⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨by decide,by decide,by decide,by decide,?_⟩,
      ⟨fun _ => by decide,fun e => (e h).elim⟩,⟨fun _ => by decide,fun e => (e h').elim⟩⟩
  all_goals intro k; simp [crossed,FastTreeFork.pair,fastTreeMomentum,fastTreeLeg_apply] <;> abel

end FastTreeLayout

end QG.Scalar.Scattering
