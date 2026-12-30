import QG.Scalar.Integration.Placement.RegisteredBlockHalves
import QG.Scalar.Integration.Emission.RegisteredColumnActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningInactiveStore

/-! Signed key–age events on the original clock blocks, with the unused
complement assigned to the same-dyad inactive label. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Recognition
open Canonical.EmissionCovariance (Data)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.OpeningInactiveStore (inactiveLabel)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open RegisteredEmission (paired paired_apply paired_covariance)
open QG.Scalar.Binding.RowMate (mateOp)
open private mateConjugate mateConjugate_apply mateConjugate_adj mate_twice
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants}

local notation "X" => (elementaryInputs c).witness

/-- The positive events and their mates give a spectral resolution on the
original carrier. The unused complement contributes one inactive atom. -/
theorem exists_linePairedEvents (Z : RegisteredClockBlocks)
    (V : FactorMap (elementaryBoundary c)) (j : ℕ) (rev : Z.s.floor ≤ j → Z.Reverses c j)
    (P : ∀ U : Set ClockLabel, MeasurableSet U → Op completedHilbert)
    (hStar : ∀ U hU, IsSelfAdjoint (P U hU))
    (hInter : ∀ U W (hU : MeasurableSet U) (hW : MeasurableSet W),
      P (U ∩ W) (hU.inter hW) = P U hU * P W hW)
    (hAdd : ∀ (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n)),
      Pairwise (fun n m => Disjoint (D n) (D m)) → ∀ v,
        HasSum (fun n => P (D n) (hD n) v) (P (⋃ n, D n) (MeasurableSet.iUnion hD) v))
    (hSupported : ∀ U hU, Z.half V.map true j * P U hU = P U hU)
    (hOff : P {y | y.1.1 ≠ j}
      (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).compl = 0)
    (hActions : ∀ U hU, AngularActions (x := X) (P U hU)) :
    ∃ R : Spectral completedHilbert ClockLabel,
      (∀ U (hU : MeasurableSet U), R.P U = paired X (P U hU) +
        if inactiveLabel j ∈ U then 1 - paired X (P univ MeasurableSet.univ) else 0) ∧
      (∀ U (hU : MeasurableSet U), inactiveLabel j ∉ U →
        R.P U * Z.half V.map true j = P U hU) ∧
      (∀ U, MeasurableSet U → Commute (Z.half V.map true j) (R.P U)) ∧
      (∀ U, MeasurableSet U → Data (x := X) (R.P U)) ∧
      ∀ v, ∀ᵐ y ∂(R.law v), y.1.1 = j := by
  let x := (elementaryInputs c).witness
  let mate := mateOp x.θ.boundary.symmetry
  let Hpos : Op x.H := Z.half V.map true j
  let Hneg : Op x.H := Z.half V.map false j
  let pos {U : Set ClockLabel} (hU : MeasurableSet U) : Op x.H := P U hU
  let live {U : Set ClockLabel} (hU : MeasurableSet U) : Op x.H := paired x (pos hU)
  let Q : Op x.H := live MeasurableSet.univ
  have hPosSupported {U : Set ClockLabel} (hU : MeasurableSet U) :
      Hpos * pos hU = pos hU :=
    hSupported U hU
  have hPosStar {U : Set ClockLabel} (hU : MeasurableSet U) : IsSelfAdjoint (pos hU) :=
    hStar U hU
  have hPosInter {U W : Set ClockLabel} (hU : MeasurableSet U) (hW : MeasurableSet W) :
      pos (hU.inter hW) = pos hU * pos hW :=
    hInter U W hU hW
  have hPosAdd (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n))
      (hDisj : Pairwise fun n m => Disjoint (D n) (D m)) (v : x.H.E) :
      HasSum (fun n => pos (hD n) v) (pos (MeasurableSet.iUnion hD) v) :=
    hAdd D hD hDisj v
  have hPlusStar : IsSelfAdjoint Hpos := (Z.half_project V.map true j).1
  have hMinusStar : IsSelfAdjoint Hneg := (Z.half_project V.map false j).1
  have hApart : Hpos * Hneg = 0 := Z.half_apart V.map j
  have hApart' : Hneg * Hpos = 0 := by
    simpa only [star_mul, hPlusStar.star_eq, hMinusStar.star_eq, star_zero] using congrArg star hApart
  have hMate : mateConjugate (x := x) Hpos = Hneg := by
    ext v
    rw [mateConjugate_apply]
    exact (Z.half_mate V j rev (mate v)).trans (congrArg Hneg (mate_twice v))
  have hPosAbs {U : Set ClockLabel} (hU : MeasurableSet U) : pos hU * Hpos = pos hU := by
    simpa only [star_mul, hPlusStar.star_eq, (hPosStar hU).star_eq] using
      congrArg star (hPosSupported hU)
  have hMateMul (A D : Op x.H) :
      mateConjugate (x := x) (A * D) = mateConjugate (x := x) A * mateConjugate (x := x) D := by
    ext v
    simp only [mateConjugate_apply, mul_apply_eq_comp, mate_twice]
  have hNegSup {U : Set ClockLabel} (hU : MeasurableSet U) :
      Hneg * mateConjugate (x := x) (pos hU) = mateConjugate (x := x) (pos hU) := by
    rw [← hMate, ← hMateMul, hPosSupported]
  have hNegAbs {U : Set ClockLabel} (hU : MeasurableSet U) :
      mateConjugate (x := x) (pos hU) * Hneg = mateConjugate (x := x) (pos hU) := by
    rw [← hMate, ← hMateMul, hPosAbs]
  have hHalfNeg {U : Set ClockLabel} (hU : MeasurableSet U) :
      Hpos * mateConjugate (x := x) (pos hU) = 0 ∧
        mateConjugate (x := x) (pos hU) * Hpos = 0 := by
    constructor
    · calc
        _ = Hpos * (Hneg * mateConjugate (x := x) (pos hU)) := by rw [hNegSup]
        _ = 0 := by rw [← mul_assoc, hApart, zero_mul]
    · calc
        _ = (mateConjugate (x := x) (pos hU) * Hneg) * Hpos := by rw [hNegAbs]
        _ = 0 := by rw [mul_assoc, hApart', mul_zero]
  have hPosNeg {U W : Set ClockLabel} (hU : MeasurableSet U) (hW : MeasurableSet W) :
      pos hU * mateConjugate (x := x) (pos hW) = 0 := calc
    _ = (pos hU * Hpos) * mateConjugate (x := x) (pos hW) := by rw [hPosAbs]
    _ = 0 := by rw [mul_assoc, (hHalfNeg hW).1, mul_zero]
  have hNegPos {U W : Set ClockLabel} (hU : MeasurableSet U) (hW : MeasurableSet W) :
      mateConjugate (x := x) (pos hU) * pos hW = 0 := calc
    _ = mateConjugate (x := x) (pos hU) * (Hpos * pos hW) := by rw [hPosSupported]
    _ = 0 := by rw [← mul_assoc, (hHalfNeg hU).2, zero_mul]
  have hLiveInter {U W : Set ClockLabel} (hU : MeasurableSet U) (hW : MeasurableSet W) :
      live (hU.inter hW) = live hU * live hW := by
    unfold live paired
    rw [hPosInter hU hW, hMateMul]
    simp only [add_mul, mul_add, hPosNeg hU hW, hNegPos hU hW, add_zero, zero_add]
  have hLiveStar {U : Set ClockLabel} (hU : MeasurableSet U) : IsSelfAdjoint (live hU) := by
    have hNeg : IsSelfAdjoint (mateConjugate (x := x) (pos hU)) := by
      apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
      rw [mateConjugate_adj, (hPosStar hU).adjoint_eq]
    exact (hPosStar hU).add hNeg
  have hLeft {U : Set ClockLabel} (hU : MeasurableSet U) : Q * live hU = live hU := by
    show live MeasurableSet.univ * live hU = live hU
    rw [← hLiveInter MeasurableSet.univ hU]
    congr 1
    exact univ_inter U
  have hRight {U : Set ClockLabel} (hU : MeasurableSet U) : live hU * Q = live hU := by
    show live hU * live MeasurableSet.univ = live hU
    rw [← hLiveInter hU MeasurableSet.univ]
    congr 1
    exact inter_univ U
  have hCompl : IsStarProjection (1 - Q) :=
    (show IsStarProjection Q from ⟨hLeft MeasurableSet.univ, hLiveStar MeasurableSet.univ⟩).one_sub
  have hHalfLive {U : Set ClockLabel} (hU : MeasurableSet U) : Commute Hpos (live hU) := by
    have hp : Commute Hpos (pos hU) := (hPosSupported hU).trans (hPosAbs hU).symm
    have hn : Commute Hpos (mateConjugate (x := x) (pos hU)) :=
      (hHalfNeg hU).1.trans (hHalfNeg hU).2.symm
    exact hp.add_right hn
  let E : Events x.H ClockLabel :=
    { P := fun U => if hU : MeasurableSet U then
        live hU + if inactiveLabel j ∈ U then 1 - Q else 0
        else 0
      unit := by
        simp only [dite_eq_left MeasurableSet.univ, mem_univ, ite_true]
        change Q + (1 - Q) = 1
        abel
      symm := fun U hU => by
        simp only [dite_eq_left hU]
        split
        · exact (hLiveStar hU).add hCompl.isSelfAdjoint
        · exact (hLiveStar hU).add (by simp)
      inter := fun U W hU hW => by
        have hA : live hU * (1 - Q) = 0 := by rw [mul_sub, mul_one, hRight, sub_self]
        have hD : (1 - Q) * live hW = 0 := by rw [sub_mul, one_mul, hLeft, sub_self]
        rw [dite_eq_left (hU.inter hW), dite_eq_left hU, dite_eq_left hW, hLiveInter hU hW]
        by_cases hu : inactiveLabel j ∈ U <;> by_cases hw : inactiveLabel j ∈ W <;>
          simp only [mem_inter_iff, hu, hw, and_self, and_false, false_and, ite_true, ite_false,
            add_mul, mul_add, hA, hD, hCompl.isIdempotentElem.eq, add_zero, zero_add] }
  have hEvent {U : Set ClockLabel} (hU : MeasurableSet U) :
      E.P U = live hU + if inactiveLabel j ∈ U then 1 - Q else 0 := by
    exact dite_eq_left hU
  have hEventApply {U : Set ClockLabel} (hU : MeasurableSet U) (v : x.H.E) :
      E.P U v = pos hU v + mate (pos hU (mate v)) + if inactiveLabel j ∈ U then v - Q v else 0 := by
    have hLive : live hU v = pos hU v + mate (pos hU (mate v)) := paired_apply x _ v
    rw [hEvent hU, add_apply, hLive]
    split <;> simp only [sub_apply, one_apply_eq_self, zero_apply]
  have hEmpty : pos MeasurableSet.empty = 0 := by
    ext v
    have h := hPosAdd (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => by simp) v
    exact (summable_const_iff _).mp h.summable
  have hEEmpty : E.P ∅ = 0 := by
    ext v
    rw [hEventApply MeasurableSet.empty, hEmpty, zero_apply, zero_apply, map_zero,
      ite_eq_right (notMem_empty _), zero_add, add_zero]
  have hEAdd (D : ℕ → Set ClockLabel) (hD : ∀ n, MeasurableSet (D n))
      (hDisj : Pairwise fun n m => Disjoint (D n) (D m)) (v : x.H.E) :
      HasSum (fun n => E.P (D n) v) (E.P (⋃ n, D n) v) := by
    have hAtom : HasSum (fun n => if inactiveLabel j ∈ D n then v - Q v else 0)
        (if inactiveLabel j ∈ ⋃ n, D n then v - Q v else 0) := by
      by_cases hu : inactiveLabel j ∈ ⋃ n, D n
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
        rw [ite_eq_left hu]
        have hSingle : HasSum (fun m => if inactiveLabel j ∈ D m then v - Q v else 0)
            (if inactiveLabel j ∈ D n then v - Q v else 0) := by
          apply hasSum_single n
          intro m hmn
          exact ite_eq_right (fun hm => (Set.disjoint_left.mp (hDisj hmn)) hm hn)
        simpa only [ite_eq_left hn] using hSingle
      · have hz (n : ℕ) : inactiveLabel j ∉ D n := fun hn => hu (mem_iUnion.mpr ⟨n, hn⟩)
        simpa only [ite_eq_right hu, ite_eq_right (hz _)] using
          (hasSum_zero : HasSum (fun _ : ℕ => (0 : x.H.E)) 0)
    have hMirror := (hPosAdd D hD hDisj (mate v)).map (mate.toLinearMap.toAddMonoidHom) mate.continuous
    change HasSum (fun n => mate (pos (hD n) (mate v)))
      (mate (pos (MeasurableSet.iUnion hD) (mate v))) at hMirror
    simpa only [hEventApply (hD _), hEventApply (MeasurableSet.iUnion hD)] using
      ((hPosAdd D hD hDisj v).add hMirror).add hAtom
  let μ := fun v => (scalarLaw E hEEmpty hEAdd v).choose
  let R : Spectral x.H ClockLabel := PVM.spectral ⟨E, hEAdd, μ, fun v => (scalarLaw E hEEmpty hEAdd v).choose_spec.1,
    fun v => (scalarLaw E hEEmpty hEAdd v).choose_spec.2⟩
  refine ⟨R, fun U hU => hEvent hU, ?_, ?_, ?_, ?_⟩
  · intro U hU hActive
    change E.P U * Hpos = pos hU
    rw [hEvent hU, ite_eq_right hActive, add_zero]
    change (pos hU + mateConjugate (x := x) (pos hU)) * Hpos = pos hU
    rw [add_mul, hPosAbs hU, (hHalfNeg hU).2, add_zero]
  · intro U hU
    change Commute Hpos (E.P U)
    rw [hEvent hU]
    apply (hHalfLive hU).add_right
    split
    · exact (Commute.one_right _).sub_right (hHalfLive MeasurableSet.univ)
    · exact Commute.zero_right _
  · intro U hU
    change Data (x := x) (E.P U)
    rw [hEvent hU]
    have hLive : Data (x := x) (live hU) := paired_covariance (hActions U hU)
    by_cases h : inactiveLabel j ∈ U
    · rw [ite_eq_left h]
      have hQ : Data (x := x) Q := paired_covariance (hActions univ MeasurableSet.univ)
      refine ⟨fun W hW => (hLive.momentum W hW).add_left
        ((Commute.one_left _).sub_left (hQ.momentum W hW)), ?_, ?_, ?_⟩
      · intro v
        simp only [add_apply, sub_apply, one_apply_eq_self, hLive.scalar v, hQ.scalar v,
          map_add, map_sub]
      · intro v
        change (live hU + (1 - Q)) (mate v) = mate ((live hU + (1 - Q)) v)
        have hL : live hU (mate v) = mate (live hU v) := hLive.mate v
        have hQ' : Q (mate v) = mate (Q v) := hQ.mate v
        simp only [add_apply, sub_apply, one_apply_eq_self, hL, hQ', map_add, map_sub]
      · intro A hA v
        simp only [add_apply, sub_apply, one_apply_eq_self, hLive.rotation A hA v,
          hQ.rotation A hA v, map_add, map_sub]
    · rw [ite_eq_right h, add_zero]
      exact hLive
  · intro v
    let U : Set ClockLabel := {y | y.1.1 ≠ j}
    have hU : MeasurableSet U := (measurableSet_eq_fun
      (measurable_fst.comp measurable_fst) measurable_const).compl
    apply ae_iff.mpr
    apply (lawZero R hU v).mpr
    let w : x.H.E := v
    change E.P U w = 0
    rw [hEventApply hU, show pos hU = 0 from hOff, zero_apply, zero_apply, map_zero,
      zero_add, ite_eq_right (by simp [U, inactiveLabel]), add_zero]

end QG.Scalar.Integration.RegisteredClockBlocks
