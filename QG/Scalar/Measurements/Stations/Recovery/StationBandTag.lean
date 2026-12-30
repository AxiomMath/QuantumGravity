import QG.Scalar.Measurements.Stations.Writing.StationProgramWait
import QG.Scalar.Measurements.Stations.Writing.StationFlagTests
import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns
import QG.Spectral.CompactDiagonal

/-! Diagonal tag tests for locality on the full equipment space. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open private stationField_total from QG.Scalar.Measurements.Stations.Writing.StationFlagTests

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {x : Realized c} {D : StationBatteryData Group Slot}
  {key : Group → Key} {L : ℝ} {hL : 0 < L}
  {w : Field x} {T : OscFrame w ι} {I : Finset ι} {i : Group} {cap : ℕ}

local notation "Tags" => StationBatteryTag ι Key Group Slot
local notation "Basis" => stationEquipmentBasis ι Key Group Slot

/-- Keep precisely the equipment coordinates satisfying the tag predicate. -/
def stationTagTest (p : Tags → Prop) : Op (StationEquipment ι Key Group Slot) :=
  boundedDiagonal Basis (fun t => if p t then (1 : ℂ) else 0) zero_le_one (by
    intro t
    by_cases ht : p t <;> simp [ht])

theorem stationTagTest_apply (p : Tags → Prop) (t : Tags) :
    stationTagTest p (stationEquipmentBasis ι Key Group Slot t) =
      if p t then stationEquipmentBasis ι Key Group Slot t else 0 := by
  let B := Basis
  apply B.repr.injective
  apply lp.ext
  funext j
  rw [stationTagTest, boundedDiagonal_repr]
  change (if p j then (1 : ℂ) else 0) * B.repr (B t) j =
    B.repr (if p t then B t else 0) j
  by_cases hj : j = t
  · subst j
    by_cases ht : p t <;> simp [ht]
  · have hz : B.repr (B t) j = 0 := by
      rw [B.repr_apply_apply]
      exact B.orthonormal.inner_eq_zero hj
    by_cases ht : p t <;> simp [ht, hz]

/-- The waited program preserves every test of numbers, flags and slots
outside its active coordinates. -/
theorem StationBatteryExchange.program_tag (X : StationBatteryExchange x D key hL T I i cap)
    (out : Slot) (u s : ℝ) (p : Tags → Prop)
    (hp : ∀ a b, (∀ j, j ∉ I → a.1.1 j = b.1.1 j) →
      (∀ j, j ≠ key i → a.1.2 j = b.1.2 j) →
      (∀ j, j ≠ i → a.2 j = b.2 j) → (p a ↔ p b)) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    Commute (pullOp (stationCopyBattery lab L u s) (X.program out)) (lab.split.right.pull (stationTagTest p)) := by
  intro lab
  let U := pullOp (stationCopyBattery lab L u s) (X.program out)
  let P := lab.split.right.pull (stationTagTest p)
  have hTest (v : x.H.E) (t : Tags) :
      P (lab.split.pair v (Basis t)) = if p t then lab.split.pair v (Basis t) else 0 := by
    dsimp only [P]
    rw [lab.split.second, stationTagTest_apply]
    split
    · rfl
    · exact (pairWith (Records.swapLegs lab.split) v).map_zero
  show U * P = P * U
  apply onTotal (stationField_total (T := T) lab.split)
  rintro ⟨⟨a, v⟩, t⟩
  let q := stationProgramTag I key i (D.nominal i) out a t
  have hSame : p q ↔ p t := by
    apply hp
    · intro j hj
      simp [q, stationProgramTag, stationExchangeTag, maskReplace, hj]
    · intro j hj
      change QG.Canonical.FlagStock.flip t.1.2 (key i) j = t.1.2 j
      rw [QG.Canonical.FlagStock.flip, Function.update_of_ne hj]
    · intro j hj
      simp [q, stationProgramTag, stationSlotSwap_apply, hj]
  have hProgram : U (lab.split.pair (T.V a v) (Basis t)) =
      if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, t.1.1 j) ≤ cap then
        cis ((s-u)*(stationEquipmentLevel D key q - stationEquipmentLevel D key t)) •
          lab.split.pair (T.V (maskReplace a t.1.1 I) v) (Basis q)
      else 0 :=
    X.programWait_basis out s u a v t
  change U (P (lab.split.pair (T.V a v) (Basis t))) =
    P (U (lab.split.pair (T.V a v) (Basis t)))
  rw [hTest]
  by_cases ht : p t
  · rw [ite_eq_left ht, hProgram]
    split
    · rw [map_smul, hTest, ite_eq_left (hSame.mpr ht)]
    · rw [map_zero]
  · rw [ite_eq_right ht, map_zero, hProgram]
    split
    · rw [map_smul, hTest, ite_eq_right (fun h => ht (hSame.mp h)), smul_zero]
    · rw [map_zero]

/-- A number move preserves tests of all the tags it leaves fixed. -/
theorem stationTagTest_move (p : Tags → Prop) (j : ι)
    (hp : ∀ a b, (∀ l, l ≠ j → a.1.1 l = b.1.1 l) → a.1.2 = b.1.2 → a.2 = b.2 → (p a ↔ p b))
    (n m : ℕ) :
    Commute (stationTagTest p) (stationNumberMove (stationEquipmentColumns ι Key Group Slot) j n m) := by
  let M := stationNumberMove (stationEquipmentColumns ι Key Group Slot) j n m
  show stationTagTest p * M = M * stationTagTest p
  apply onTotal (basisTotal Basis)
  rintro ⟨⟨a, y⟩, d⟩
  let t : Tags := ((a, y), d)
  let q : Tags := ((changeNumber a j m, y), d)
  have hSame : p q ↔ p t := by
    apply hp q t _ rfl rfl
    intro l hl
    change changeNumber a j m l = a l
    rw [changeNumber, Function.update_of_ne hl]
  have hMove : M (Basis t) = if a j = n then Basis q else 0 := by
    change M (Basis ((a, y), d)) = _
    rw [← stationEquipmentColumns_ket (a, y) d, stationNumberMove_apply,
      stationEquipmentColumns_ket]
  change stationTagTest p (M (Basis t)) = M (stationTagTest p (Basis t))
  rw [stationTagTest_apply]
  by_cases ht : p t
  · rw [ite_eq_left ht, hMove]
    split
    · rw [stationTagTest_apply, ite_eq_left (hSame.mpr ht)]
    · rw [map_zero]
  · rw [ite_eq_right ht, map_zero, hMove]
    split
    · rw [stationTagTest_apply, ite_eq_right (fun h => ht (hSame.mp h))]
    · rw [map_zero]

end QG.Scalar.Measurements.Stations
