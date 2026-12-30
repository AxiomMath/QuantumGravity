import QG.Scalar.Measurements.Stations.Readout.StationSharpEncoded
import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLogical

/-! Reading the aligned physical word on the whole code with arbitrary idle vectors. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open private stationLevel_pos from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

open private survivorLetter from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

private theorem logicalSurvivorLetter {ι : Type} [h : Fintype ι] (d d' : DecidableEq ι)
    (a : ℕ) (b : ι → Bit) : @survivorLetter ι d h a b = @survivorLetter ι d' h a b := by
  rw [Subsingleton.elim d d']

private def logicalLetters {ι : Type} [Fintype ι] (a : ℕ) {H : Hilbert} (t : (ι → ℕ) → H.E)
    (d : ι → Bit) : H.E :=
  ∑ r : StationLetterIndex ι, stationLetterWeight a d r • t (stationLetterNumber a r)

private theorem logicalNumberEntry {N : ℕ} {k : Scale N} {C : Encoder}
    (E : Code k C) (Q : Mask) (hQ : Q.card = 3)
    (X : Op (StationRows.Logical k)) (O : Op (SurvivorNumber k Q))
    (hO : ∀ i j m, ⟪survivorNumberCol C Q i m, O (survivorNumberCol C Q j m)⟫_ℂ =
      ⟪ket i,X (ket j)⟫_ℂ)
    {H : Hilbert} (v w : (k.Ports → ℕ) → H.E) (Y : Op H) (z : ℂ) :
    let e : SurvivorPorts k Q ↪ k.Ports := ⟨Subtype.val,Subtype.val_injective⟩
    (∀ p q, ⟪v p,Y (w q)⟫_ℂ =
      if (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2 then
        ⟪stationCountBasis _ (stationNumberRestrict e p).1,
          O (stationCountBasis _ (stationNumberRestrict e q).1)⟫_ℂ * z else 0) →
    ∀ i j : k.Data,
    ⟪∑ b : k.Codewords, ⟪ket b,E.encode (ket i)⟫_ℂ •
        ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level b r • v (stationLetterNumber k.level r),
      Y (∑ d : k.Codewords, ⟪ket d,E.encode (ket j)⟫_ℂ •
        ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level d r • w (stationLetterNumber k.level r))⟫_ℂ =
      ⟪StationRows.corrupted E 0 i,X (StationRows.corrupted E 0 j)⟫_ℂ * z := by
  intro e h i j
  let word (t : (k.Ports → ℕ) → H.E) (d : k.Codewords) :=
    ∑ r : StationLetterIndex k.Ports, stationLetterWeight k.level d r • t (stationLetterNumber k.level r)
  refine stationSurvivorLogical E Q hQ X O hO (word v) (word w) Y z ?_ i j
  intro b d
  have hWord (t : (k.Ports → ℕ) → H.E) (b : k.Codewords) :
      word t b = logicalLetters k.level t b := by
    unfold word logicalLetters
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp
  rw [hWord, hWord]
  have hNum := stationLetterRestrict e (stationLevel_pos k) v w Y O z (by
    intro p q
    by_cases hpq : (stationNumberRestrict e p).2 = (stationNumberRestrict e q).2
    · simpa only [ite_eq_left hpq] using h p q
    · simpa only [ite_eq_right hpq] using h p q) b d
  refine hNum.trans ?_
  by_cases he : ∀ j : k.Ports, j ∉ Set.range e → b j = d j
  case neg =>
    have he' : ¬∀ j : k.Ports, j ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b j = d j := he
    rw [ite_eq_right he, ite_eq_right he']
  have he' : ∀ j : k.Ports, j ∉ Set.range (fun p : SurvivorPorts k Q => p.val) → b j = d j := he
  rw [ite_eq_left he, ite_eq_left he']
  apply congrArg (fun c : ℂ => c * z)
  refine congrArg₂ (fun x y : (SurvivorNumber k Q).E => ⟪x,O y⟫_ℂ) ?_ ?_
  · exact logicalSurvivorLetter _ _ k.level (b ∘ e)
  · exact logicalSurvivorLetter _ _ k.level (d ∘ e)

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

theorem logical_entry (mask : Mask) (r : Record) (hr : r ∈ T.records) (V : Unitary Y Y)
    (hV : B.Transfers mask r hr V) :
    let C₁ := stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)
    ∀ (Q : Mask), Q.card = 3 →
    ∀ (U : Unitary B.readLab.equipment B.readLab.equipment),
      StationRows.PassiveUndo A.layout C₁ Q U →
    ∀ (F : StationColumnFactor C₁ (survivorReceiverIndex A.layout Q)),
    (∀ i : k.Ports, i.2.2 ∈ Q → ∀ j, (i.2.1,i.2.2,j) ∈ stationEnabledRows D mask r hr) →
    ∀ (O : Op (SurvivorNumber k Q)) (X : Op (StationRows.Logical k)),
    (∀ i j m, ⟪survivorNumberCol C₅ Q i m, O (survivorNumberCol C₅ Q j m)⟫_ℂ =
      ⟪ket i,X (ket j)⟫_ℂ) →
    ∀ (i j : k.Data) (y z : B.idle.E),
      ⟪V (B.R.pair x.o (B.encoded (ket i) y)), B.R.right.pull (B.U.left.pull
        (B.X.right.pull (pullOp U (F.split.left.pull O))))
        (V (B.R.pair x.o (B.encoded (ket j) z)))⟫_ℂ =
      ⟪StationRows.corrupted E 0 i,X (StationRows.corrupted E 0 j)⟫_ℂ * ⟪y,z⟫_ℂ := by
  intro C₁ Q hQ U hUndo F hRows O X hO i j y z
  rw [B.encoded_number, B.encoded_number]
  exact logicalNumberEntry E Q hQ X O hO (fun n => V (B.number n y)) (fun n => V (B.number n z))
    _ ⟪y,z⟫_ℂ (fun p q => B.number_entry mask r hr V hV Q U hUndo F hRows O p q y z) i j

end StationSharpRows

end QG.Scalar.Measurements.Stations
