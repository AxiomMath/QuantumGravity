import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryMixerSelection

/-! The canonical microscopic walk on the body Hilbert sum of the
original field, with the strong exit from the same reciprocal gate. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

variable {c : Constants} {s : IdleLaw.Setting} {F : Barrier}
variable (x : Realized c) (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s) (g : Gates F d)

/-- Assemble the original coherent columns, reciprocal contact, free
shift and two circle resolutions. The exit is the strong limit on the
whole body Hilbert sum. Only positive-level vacuum decay is required. -/
def physicalWalk
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0)) :
    Walk x H g where
  K := visitHilbert d x.H
  body := visitBody d x.H
  empty := visitEmpty d x.H
  ground := visitBody_ground d x.H
  separate := visitBody_separate d x.H
  dense := visitBody_dense d x.H
  slot := visitPhysicalSlot x H d hs
  allocation := visitSlot_allocation x H d _ _
  C := visitContact g (visitPhysicalSlot x H d hs)
  matrix := visitContact_matrix g (visitPhysicalSlot x H d hs)
  S := visitFree d x
  step := visitFree_expVec d x
  Sfull := visitFreeLift d (visitFree d x)
  free := visitFreeLift_body d (visitFree d x)
  U := visitStep x H d hs g
  visit := fun _ => rfl
  out := (visitExit_of_vacuum_decay x H d hs g decay).choose
  exitWave v := by
    have he : (fun n : ℕ => visitExitAt (visitStep x H d hs g) (visitFree d x)
        (visitEmpty d x.H) n v) = _ := funext fun n =>
      visitExitAt_apply (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H) n v
    exact he ▸ (visitExit_of_vacuum_decay x H d hs g decay).choose_spec v
  energy := visitGridEnergy x d
  grid := visitGridEnergy_bounded x d
  circle := visitCircle (visitStep x H d hs g)
  spectral := ⟨visitCircle_branch _, visitCircle_cis _⟩
  emitted := visitCircle (visitFree d x)
  dispersed := ⟨visitCircle_branch _, visitCircle_cis _⟩

/-- Select one physical walk using the same tuple for the entire strict
menu. Its gate at every later visit is the reciprocal stationary gate
made from the selected mixers and the supplied allocation. -/
theorem exists_stationaryWalk_of_open (hs : 0 < spacing s) (B : StationaryContactData d) (D : Allocation d)
    (hRadiates : ∀ m, main d m ∨ lowRange d m →
      ∃ i, ordinaryVacuumResidual D F m i < 1)
    (J : Finset ℕ) (G : Set (MixerTuple fun j : J => dimension d j.val))
    (hG : IsOpen G) (hGne : G.Nonempty) :
    ∃ (A : StationaryContactData d) (Y : Walk x H (stationaryGates A D F)),
      (fun j : J => (⟨A.mix j.val, A.unitary j.val⟩ : LevelMixer (dimension d j.val))) ∈ G ∧
      Y.K = visitHilbert d x.H := by
  obtain ⟨A, hA, hdecay⟩ := stationary_mix_of_open B D hRadiates J G hG hGne
  exact ⟨A, physicalWalk x H d hs (stationaryGates A D F) hdecay, hA, rfl⟩

end QG.Scalar.Microscopic
