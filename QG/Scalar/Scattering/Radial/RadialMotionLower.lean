import QG.Scalar.Scattering.Radial.RadialMotionFlow
import QG.Scalar.Scattering.Radial.RadialMotionUpperCore
import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.Radial.RadialMotionActive
import QG.Scalar.Scattering.Radial.RadialMotionEntry
import QG.Scalar.Scattering.Radial.RadialKernelRotation
import QG.Scalar.Scattering.Radial.RadialShiftMotionSum
import QG.Scalar.Scattering.Radial.RadialTransformMotion

/-! Covariance of both low-clock flows. In the splice the full generator
and the angular replacement are tested on the same low-count projection. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical RadialForms LowerClock

variable {c : Constants} {x : Realized c} {A : CollisionData} {p : Packets x}
    {ϑ : LogMass.Cutoff} {bands : ActiveBands.Data} {B : ℝ}
    (S : RadialMotion)

private theorem shift_invariant (d : HardShift.Data c B) :
    S.PairInvariant c (shiftPair d) (fun u v =>
      HardShift.Domain d u ∧ SymmetricSector (cartesian c v)) := by
  intro ι _ _ W hW u u' v v' _ _ _ _ h h' hu hv
  exact S.shiftPair_sum d W hW u u' v v' (fun i => (h i).1) (fun i => (h i).2)
    (fun i => (h' i).1) (fun i => (h' i).2) hu hv

private theorem shift_motion (d : HardShift.Data c B) (N : ℕ) {u v : x.H.E} {a b : ℂ}
    (ha : shiftEntry d N u v a) (hb : shiftEntry d N (S.act x u) (S.act x v) b) :
    b = S.scalar a := by
  dsimp only [shiftEntry] at ha hb
  rw [S.cut_commute x B N u, S.cut_commute x B N v] at hb
  obtain ⟨ha,rfl⟩ := ha
  obtain ⟨hb,rfl⟩ := hb
  simp only [map_sub, scalar_conj, raising, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun n hn => S.lifted_motion (S.shift_invariant d)
      (ha n hn).1 (hb n hn).1
  · exact Finset.sum_congr rfl fun n hn => congrArg conj
      (S.lifted_motion (S.shift_invariant d) (ha n hn).2 (hb n hn).2)

private theorem band_motion (L : LowerClock.Data p A ϑ bands B) (j N : ℕ)
    {u v : x.H.E} (h : bandDomain p A ϑ bands j N u v)
    (h' : bandDomain p A ϑ bands j N (S.act x u) (S.act x v)) :
    band p A ϑ bands j N (S.act x u) (S.act x v) = S.scalar (band p A ϑ bands j N u v) := by
  simp only [band, map_sum]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun n hn => ?_
  have hr : 2 ≤ a-n := by have := Finset.mem_range.mp hn; omega
  have hs : 2 ≤ b-n := by have := Finset.mem_range.mp hn; omega
  have hK : S.EntryInvariant p (ActiveBands.block bands A c j (a-n) (b-n)) :=
    S.entry_sum p hr hs _ (activeBlock_reflections bands A c j _ _)
      (fun R hR k l => activeBlock_rotation bands A c j R hR k l hr hs)
      (L.offPoles _ _ hr hs)
  exact S.lifted_motion (active_invariant hK hr hs ϑ
    (w := some (ActiveBands.width bands j)) (ActiveBands.width_bounds bands j))
    (h a ha b hb n hn) (h' a ha b hb n hn)

private theorem splice_motion
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    (L : LowerClock.Data p A ϑ bands B) (N : ℕ) {u v : x.H.E} {a b : ℂ}
    (ha : splice p A ϑ bands B L.total.op N u v a)
    (hb : splice p A ϑ bands B L.total.op N (S.act x u) (S.act x v) b) :
    b = S.scalar a := by
  have hl : Function.Commute (low x B) (S.act x) := S.energy_commute measurableSet_Ioo
  have ht : Function.Commute L.total.op (S.act x) := S.carrier_commute L.total
  have hd : Function.Commute (low x B * L.total.op * low x B : Op x.H) (S.act x) :=
    (hl.comp_left ht).comp_left hl
  dsimp only [splice] at ha hb
  rw [S.cut_commute x B N u, S.cut_commute x B N v] at hb
  obtain ⟨w,i,d,hw,hi,hj,hd₁,rfl⟩ := ha
  obtain ⟨w',i',d',hw',hi',hj',hd₂,rfl⟩ := hb
  have he : d' = S.scalar d := hd₂.unique ((S.scalar_sum hd₁).congr_fun fun j =>
    S.band_motion L j N (hj j) (hj' j))
  rw [S.totalEntry_motion hK hd hw hw', S.totalEntry_motion hK hd hi hi', he, map_add, map_sub]

theorem lower_commute
    (hK : ∀ u y, Graph x.K.operator u y → Graph x.K.operator (S.act x u) (S.act x y))
    (L : LowerClock.Data p A ϑ bands B) (v : x.H.E) :
    L.apply (S.act x v) = S.act x (L.apply v) := by
  have hs := S.flow_commute L.shift L.displaced
    (fun N _ _ _ _ _ _ _ _ _ => S.shift_motion L.shifts N)
  have hi := S.flow_commute L.insert L.lifted
    (fun N _ _ _ _ _ _ _ _ _ => S.splice_motion hK L N)
  change L.insert.run 1 (L.shift.run 1 (S.act x v)) = _
  rw [hs, hi]
  rfl

end QG.Scalar.Scattering.RadialMotion
