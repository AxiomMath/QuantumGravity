import QG.Scalar.BlackHoles.Records.Memory.JoinOldMemoryColumns

/-! Exact finite sections of the physical memory in the recorded join digits. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private theorem joinInOld (Q : Plan M A i h d ε C δ) : joinOnlyPart Q ⊆ Q.radiation.old :=
  Finset.sdiff_subset

/-- Recorded old digits outside the join, retained as spectator coordinates. -/
abbrev joinOldSpectator (Q : Plan M A i h d ε C δ) := Q.radiation.old \ joinOnlyPart Q

private def joinDigit (Q : Plan M A i h d ε C δ) (s : OldString Q.radiation) :
    CutString (joinOnlyPart Q) := fun j => s ⟨j.val, joinInOld Q j.property⟩

private def joinSpectatorDigit (Q : Plan M A i h d ε C δ) (s : OldString Q.radiation) :
    CutString (joinOldSpectator Q) := fun j => s ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩

private def insertJoinDigits (Q : Plan M A i h d ε C δ) (a : CutString (joinOldSpectator Q)) :
    CutString (joinOnlyPart Q) ↪ OldString Q.radiation :=
  ⟨fun s j => if hj : j.val ∈ joinOnlyPart Q then s ⟨j.val, hj⟩
    else a ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hj⟩⟩, by
    intro s t est
    funext j
    have he := congrFun est ⟨j.val, joinInOld Q j.property⟩
    simpa only [dite_eq_left j.property] using he⟩

private theorem insertJoinDigits_apply (Q : Plan M A i h d ε C δ)
    (a : CutString (joinOldSpectator Q)) (s : CutString (joinOnlyPart Q)) (j : OldIndex Q.radiation) :
    insertJoinDigits Q a s j = if hj : j.val ∈ joinOnlyPart Q then s ⟨j.val, hj⟩
    else a ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hj⟩⟩ := rfl

private theorem insertJoinDigits_eq_iff (Q : Plan M A i h d ε C δ)
    (a : CutString (joinOldSpectator Q)) (s : CutString (joinOnlyPart Q)) (b : OldString Q.radiation) :
    insertJoinDigits Q a s = b ↔ s = joinDigit Q b ∧ a = joinSpectatorDigit Q b := by
  constructor
  · intro hEq
    constructor
    · funext j
      have he := congrFun hEq ⟨j.val, joinInOld Q j.property⟩
      simpa only [insertJoinDigits_apply, dite_eq_left j.property, joinDigit] using he
    · funext j
      have he := congrFun hEq ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩
      simpa only [insertJoinDigits_apply,
        dite_eq_right (Finset.mem_sdiff.mp j.property).2, joinSpectatorDigit] using he
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : j.val ∈ joinOnlyPart Q
    · simp only [insertJoinDigits_apply, dite_eq_left hj, joinDigit]
    · simp only [insertJoinDigits_apply, dite_eq_right hj, joinSpectatorDigit]

/-- Read one complementary old string while retaining every join digit. -/
def oldJoinSection (Q : Plan M A i h d ε C δ) (a : CutString (joinOldSpectator Q)) :
    Between (OldRegister Q.radiation) (Register (CutString (joinOnlyPart Q))) :=
  (labelIso (insertJoinDigits Q a)).toContinuousLinearMap.adjoint

private theorem oldJoinSection_ket (Q : Plan M A i h d ε C δ)
    (a : CutString (joinOldSpectator Q)) (s : OldString Q.radiation) :
    oldJoinSection Q a (ket s) = if a = joinSpectatorDigit Q s then ket (joinDigit Q s) else 0 := by
  apply eqByTotal (ket_total (CutString (joinOnlyPart Q)))
  intro b
  rw [oldJoinSection, ContinuousLinearMap.adjoint_inner_right]
  change ⟪labelIso (insertJoinDigits Q a) (ket b), ket s⟫_ℂ = _
  rw [labelIso_ket, ket_inner]
  by_cases ha : a = joinSpectatorDigit Q s
  · rw [ite_eq_left ha, ket_inner, insertJoinDigits_eq_iff, and_iff_left ha]
  · have hb : insertJoinDigits Q a b ≠ s := fun h => ha ((insertJoinDigits_eq_iff Q a b s).mp h).2
    rw [ite_eq_right ha, ite_eq_right hb, inner_zero_right]

private theorem guideIdentical_iff_joinSpectator (Q : Plan M A i h d ε C δ)
    (π : Path Q.timing) (s t : OldString Q.radiation) :
    identical Q.tape (joinOnlyPart Q)ᶜ (guideString Q.radiation π s) (guideString Q.radiation π t) ↔
      joinSpectatorDigit Q s = joinSpectatorDigit Q t := by
  constructor
  · intro hEq
    funext j
    let hj := Finset.mem_sdiff.mp j.property
    have he := hEq j.val (Finset.mem_compl.mpr hj.2)
    simpa only [guideString, dite_eq_left hj.1, joinSpectatorDigit] using he
  · intro hEq j hj
    by_cases ho : j ∈ Q.radiation.old
    · have h := congrFun hEq ⟨j, Finset.mem_sdiff.mpr ⟨ho, Finset.mem_compl.mp hj⟩⟩
      simpa only [guideString, dite_eq_left ho, joinSpectatorDigit] using h
    · simp only [guideString, dite_eq_right ho]

set_option maxHeartbeats 1000000 in
/-- The bounded physical detector compression is the sum over the actual
complementary old digits, including its off-diagonal join entries. -/
theorem oldMemory_joinSection_pull (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (T : Op (Register (CutString (joinOnlyPart Q)))) :
    let S := joinOnlyPart Q
    let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    isometry (V.oldReceipt.memory q) ((V.line.detector q).pull X) =
      ∑ a : CutString (joinOldSpectator Q), sandwich (oldJoinSection Q a) T := by
  intro S X
  apply op_ext_ket (ι := OldString Q.radiation)
  intro s t
  rw [show isometry (V.oldReceipt.memory q) ((V.line.detector q).pull X) =
    sandwich (V.oldReceipt.memory q).toContinuousLinearMap ((V.line.detector q).pull X) from rfl,
    sandwichEntry]
  change ⟪V.oldReceipt.memory q (ket s), (V.line.detector q).pull
    (V.read.d.read (joinOnlyPart Q) (isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).symm.toLinearIsometry T))
    (V.oldReceipt.memory q (ket t))⟫_ℂ = _
  rw [memory_old_subcut_entry V hq π (joinInOld Q) T,
    guideIdentical_iff_joinSpectator, sum_apply, inner_sum]
  have hsection (a : CutString (joinOldSpectator Q)) :
      ⟪ket s, sandwich (oldJoinSection Q a) T (ket t)⟫_ℂ =
        if a = joinSpectatorDigit Q s ∧ a = joinSpectatorDigit Q t then
          ⟪ket (joinDigit Q s), T (ket (joinDigit Q t))⟫_ℂ else 0 := by
    rw [sandwichEntry, oldJoinSection_ket Q a s, oldJoinSection_ket Q a t]
    by_cases hs : a = joinSpectatorDigit Q s
    · by_cases ht : a = joinSpectatorDigit Q t
      · rw [ite_eq_left hs, ite_eq_left ht, ite_eq_left ⟨hs, ht⟩]
      · rw [ite_eq_left hs, ite_eq_right ht, ite_eq_right (fun h => ht h.2), map_zero, inner_zero_right]
    · have hab : ¬ (a = joinSpectatorDigit Q s ∧ a = joinSpectatorDigit Q t) := fun he => hs he.1
      rw [ite_eq_right hs, ite_eq_right hab, inner_zero_left]
  rw [Finset.sum_congr rfl (fun a _ => hsection a), Finset.sum_eq_single (joinSpectatorDigit Q s)]
  · by_cases he : joinSpectatorDigit Q s = joinSpectatorDigit Q t
    · rw [ite_eq_left he, ite_eq_left (show joinSpectatorDigit Q s = joinSpectatorDigit Q s ∧
        joinSpectatorDigit Q s = joinSpectatorDigit Q t from ⟨rfl, he⟩)]
      rfl
    · rw [ite_eq_right he, ite_eq_right (show ¬ (joinSpectatorDigit Q s = joinSpectatorDigit Q s ∧
        joinSpectatorDigit Q s = joinSpectatorDigit Q t) from fun hz => he hz.2)]
  · intro a _ ha
    rw [ite_eq_right (fun h => ha h.1)]
  · simp

/-- The old-register vector associated to a coherent physical body section. -/
def admittedOldDigitVector (V : Run Q r) (v : Letters.E) (j : Fin (D d R Q.start)) :
    (OldRegister Q.radiation).E :=
  ∑ l : Fin Q.load.old, Q.load.coeff v l j 0 • V.inverse.oldInput (ket l)

/-- Exact form identity on the installed physical memory in the finite
counting-measure array of actual body and complementary old sections. -/
theorem joinOldMemoryForm_eq_sections (V : Run Q r) {q : ℝ} (hq : loadTime R + 2 ≤ q)
    (π : Path Q.timing) (T : Op (Register (CutString (joinOnlyPart Q)))) (v : Letters.E) :
    joinOldMemoryForm V q T v = ∑ j : Fin (D d R Q.start),
      ∑ a : CutString (joinOldSpectator Q),
        (⟪oldJoinSection Q a (admittedOldDigitVector V v j),
          T (oldJoinSection Q a (admittedOldDigitVector V v j))⟫_ℂ).re := by
  rw [joinOldMemoryForm_eq_bodyColumns]
  dsimp only
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : joinOldMemoryBodyColumn V q v j = V.oldReceipt.memory q (admittedOldDigitVector V v j) := by
    simp only [joinOldMemoryBodyColumn, admittedOldDigitVector, map_sum, map_smul]
  rw [hj, ← Complex.re_sum]
  apply congrArg Complex.re
  let w := admittedOldDigitVector V v j
  let X := V.read.d.read (joinOnlyPart Q)
    (isometry (V.occupiedRead.coords.layout (joinOnlyPart Q)).symm.toLinearIsometry T)
  let Y := (V.line.detector q).pull X
  calc
    _ = ⟪w, isometry (V.oldReceipt.memory q) Y w⟫_ℂ :=
      (sandwichEntry (V.oldReceipt.memory q).toContinuousLinearMap Y w w).symm
    _ = _ := by
      have hY : isometry (V.oldReceipt.memory q) Y =
          ∑ a : CutString (joinOldSpectator Q), sandwich (oldJoinSection Q a) T :=
        oldMemory_joinSection_pull V hq π T
      rw [hY, sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun a _ => sandwichEntry _ _ _ _

end QG.Scalar.Records
