import QG.Scalar.Scattering.PairComparison.PairShiftEntry
import QG.Scalar.Scattering.Radial.RadialMotionFlow
import QG.Scalar.Scattering.Radial.RadialMotionUpperCore
import QG.Scalar.Scattering.Radial.RadialMotionSpectator
import QG.Scalar.Scattering.Radial.RadialShiftMotionSum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

/-! Covariance of the bounded pair-shift flow under radial motions. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight)

open private RowRotation.spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem pairShiftScalar_onSector (S : RadialMotion) (c : Constants) (u : Sector 2) :
    pairShiftScalar (S.onSector c u) = S.onSector c (pairShiftScalar u) := by
  funext q i
  cases S with
  | sign =>
    simp only [pairShiftScalar, onSector]
    split_ifs <;> simp
  | mate =>
    simp only [pairShiftScalar, onSector]
    split_ifs <;> simp
  | spatial y =>
    simp only [pairShiftScalar, onSector]
    split_ifs <;> simp
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    let w := u (vacancyShellIsometry R.symm 2 q)
    change (if allScalar i then spinMix R w i else 0) =
      spinMix R (fun j => if allScalar j then w j else 0) i
    unfold spinMix
    calc
      _ = ∑ j, if allScalar i then spinWeight R i j * w j else 0 := by
        by_cases hi : allScalar i <;> simp [hi]
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : spinWeight R i j = 0
        · simp [h]
        · have hij : allScalar i ↔ allScalar j :=
            ⟨fun hi k => (RowRotation.spinWeight_scalar_iff R h k).mp (hi k),
              fun hj k => (RowRotation.spinWeight_scalar_iff R h k).mpr (hj k)⟩
          by_cases hi : allScalar i
          · simp [hi, hij.mp hi]
          · have hj : ¬allScalar j := fun h => hi (hij.mpr h)
            simp [hi, hj]

private theorem pairShiftInvariant (S : RadialMotion) (d : HardShift.Data c B) :
    S.PairInvariant c (fun a b => LowerClock.shiftPair d (pairShiftScalar a) b)
      (fun a b => HardShift.Domain d (pairShiftScalar a) ∧ SymmetricSector (cartesian c b)) := by
  intro ι _ _ W hW u u' v v' _ _ _ _ h h' hu hv
  refine S.shiftPair_sum d W hW (fun i => pairShiftScalar (u i))
    (fun i => pairShiftScalar (u' i)) v v' (fun i => (h i).1) (fun i => (h i).2)
    (fun i => (h' i).1) (fun i => (h' i).2) ?_ hv
  intro a
  filter_upwards [hu a] with q hq
  funext j
  change (if allScalar j then u' a q j else 0) =
    (∑ i, W a i • S.onSector c (pairShiftScalar (u i))) q j
  rw [congrFun hq j]
  by_cases hj : allScalar j <;>
    simp [← pairShiftScalar_onSector, pairShiftScalar, hj, Finset.sum_apply, Pi.smul_apply]

private theorem pairShiftEntry_motion (S : RadialMotion) (d : HardShift.Data c B)
    (N : ℕ) {u v : x.H.E} {a b : ℂ}
    (ha : pairShiftEntry x d N u v a)
    (hb : pairShiftEntry x d N (S.act x u) (S.act x v) b) : b = S.scalar a := by
  dsimp only [pairShiftEntry] at ha hb
  rw [S.cut_commute x B N u, S.cut_commute x B N v] at hb
  obtain ⟨ha,rfl⟩ := ha
  obtain ⟨hb,rfl⟩ := hb
  simp only [map_sub, scalar_conj, map_sum]
  apply congrArg₂ (· - ·)
  · exact Finset.sum_congr rfl fun n hn => S.lifted_motion (S.pairShiftInvariant d)
      (ha n hn).1 (hb n hn).1
  · exact Finset.sum_congr rfl fun n hn => congrArg conj
      (S.lifted_motion (S.pairShiftInvariant d) (ha n hn).2 (hb n hn).2)

/-- Any flow with the scalar pair-shift entries commutes with radial motion. -/
theorem pairShift_commute (S : RadialMotion) {d : HardShift.Data c B} (F : RadialGroup.Flow x)
    (he : F.entries (pairShiftEntry x d)) (s : ℝ) (v : x.H.E) :
    F.run s (S.act x v) = S.act x (F.run s v) :=
  S.flow_commute F he (fun N _ _ _ _ _ _ _ _ _ => S.pairShiftEntry_motion d N) s v

end QG.Scalar.Scattering.RadialMotion
