import QG.Scalar.Measurements.Stations.Recovery.StationBandSeparate
import QG.Scalar.Measurements.Stations.Recovery.StationDataProduct
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs

/-! The installed reader-equipment marginal of the ordinary band fold. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness
open Canonical Canonical.Stations Canonical.StationFlags
open scoped Classical

open ScalarModel.Stations (groupAt)
open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs
open private stationOrdinaryCommand_commute_equipment
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand

private theorem stationBandDrivenPremises {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N}
    {L C : ℝ} {S : History → Tangent}
    {A : Slots P k} {T : PilotPlan w P N L C}
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis) (hx : x.θ.boundary = a.boundary F basis)
    (lab : Apparatus x) (D : Reader w S A T) (β : P.box) (hL : 0 < L)
    {K I V Y I₀ I₁ : Hilbert} (X : Split lab.equipment D.lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y) (J₀ : Split lab.H I₀ Y) (J₁ : Split D.lab.H I₁ Y)
    (h₀ : ∀ B, R.left.pull B = J₀.left.pull (lab.split.left.pull B))
    (h₁ : ∀ B, R.left.pull B = J₁.left.pull (D.lab.split.left.pull B))
    (e₀ : ∀ B, J₀.left.pull (lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B)))
    (e₁ : ∀ B, J₁.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B)))
    (writeCommand : Fin k.s → ℝ → Op lab.H)
    (hw : ∀ i j, i ≠ j → ∀ s t, StationEquipmentApart R
      (J₀.left.pull (writeCommand i s)) (J₀.left.pull (writeCommand j t)))
    (hd : StationReaderApart D) (mask : Mask) (r : ScalarModel.Stations.Record)
    (V₀ V₁ : Fin k.s → ℝ → Unitary Y Y)
    (hV₀ : ∀ i, StationSolution (fun s => J₀.left.pull
      (writeCommand i s)) 0 (V₀ i))
    (hV₁ : ∀ i, StationSolution (fun s => J₁.left.pull
      (∑ l, stationReaderCommand a F basis hx D β hL r mask (i,l) s)) T.finish (V₁ i))
    (t u : ℝ) :
    let bandUnitary := fun j => (V₀ j t).trans (V₁ j u)
    (∀ i j : Fin k.s, i ≠ j →
      StationEquipmentApart R (unitaryOp (bandUnitary i)) (unitaryOp (bandUnitary j))) ∧
    (∀ (B : Op D.lab.equipment) (j : Fin k.s),
      (∀ l s, Commute (pullOp (stationCopyBattery D.lab L T.finish s) (D.programV mask r (j,l)))
        (D.lab.split.right.pull B)) →
      Commute (unitaryOp (bandUnitary j)) (R.right.pull (U.left.pull (X.right.pull B)))) := by
  let ho := Cutoffs.vacuumNorm x.D
  let readCommand := stationReaderCommand a F basis hx D β hL r mask
  let write (j : Fin k.s) (s : ℝ) := J₀.left.pull (writeCommand j s)
  let read (j : Fin k.s) (s : ℝ) := J₁.left.pull (∑ l : Fin 5 × Fin A.layout.rows, readCommand (j,l) s)
  let readerReturn (j : StationRows.Group k A.layout.rows) :=
    stationDateReturn a F basis hx D.lab S (P.z β.val) hL
      (D.date r j) (D.frame r j) (A.layout.group j)
  have hReadSum (j : Fin k.s) (s : ℝ) :
      read j s = ∑ l : Fin 5 × Fin A.layout.rows, J₁.left.pull (readCommand (j,l) s) :=
    map_sum J₁.left.pull _ _
  have hReaderApart (j m : Fin k.s) (hjm : j ≠ m) (s v : ℝ) :
      StationEquipmentApart R (read j s) (read m v) := by
    rw [hReadSum j s, hReadSum m v]
    apply StationEquipmentApart.sum x.o ho
    intro l n
    apply StationEquipmentApart.idle _ x.o ho J₁ R h₁
    apply StationEquipmentApart.command
    · exact (readerReturn (j,l) s).equipment
    · exact (readerReturn (m,n) v).equipment
    · exact hd mask mask r r (j,l) (m,n) (fun h => hjm (congrArg Prod.fst h)) s v
  have hEquip (C₀ : Op lab.equipment) (C₁ : Op D.lab.equipment) :
      Commute (J₀.left.pull (lab.split.right.pull C₀))
        (J₁.left.pull (D.lab.split.right.pull C₁)) := by
    rw [e₀, e₁]
    exact stationPrefixIdle_commute (Records.swapLegs R)
      (stationPrefixIdle_commute U (Records.split_commute X C₀ C₁))
  have hCross (j m : Fin k.s) (s v : ℝ) : StationEquipmentApart R (write j s) (read m v) :=
    stationEquipmentLabs x.o ho R lab.split D.lab.split J₀ J₁ h₀ h₁ hEquip
      (writeCommand j s) (∑ l : Fin 5 × Fin A.layout.rows, readCommand (m,l) v)
  constructor
  · intro i j hij
    exact stationBandSeparate R x.o ho (hV₀ i) (hV₁ i) (hV₀ j) (hV₁ j)
      (hw i j hij) (hCross i j)
      (fun s v => (hCross j i v s).symm x.o ho) (hReaderApart i j hij) t u
  · intro B j hLocal
    let test := U.left.pull (X.right.pull B)
    have hTest : R.right.pull test = J₁.left.pull (D.lab.split.right.pull B) := (e₁ B).symm
    have hWriterCommute (s : ℝ) : Commute (write j s) (R.right.pull test) := by
      apply stationEquipmentLab_commute x.o ho lab.split J₀ (writeCommand j s)
      · intro C₀
        rw [← h₀ C₀]
        exact (Records.split_commute R C₀ test).symm
      · intro C₀
        rw [hTest]
        exact (hEquip C₀ B).symm
    have hReaderCommute (s : ℝ) : Commute (read j s) (R.right.pull test) := by
      rw [hReadSum, hTest]
      apply Commute.sum_left
      intro l _
      apply stationPrefixIdle_commute J₁
      apply stationOrdinaryCommand_commute_equipment
      · exact (readerReturn (j,l) s).equipment
      · exact hLocal l s
    exact ((hV₁ j).commutes (R.right.pull test) hReaderCommute u).mul_left
      ((hV₀ j).commutes (R.right.pull test) hWriterCommute t)

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N}
    {L C : ℝ} {S : History → Tangent} {C₅ : Encoder} {E : Code k C₅}
    {A : Slots P k} {θ : P.box} {T : PilotPlan w P N L C}
    (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis) (hx : x.θ.boundary = a.boundary F basis)
    (W : Writer w S P A E θ L C) (D : Reader w S A T) (β : P.box) (hL : 0 < L)
    {K I V Y I₀ I₁ : Hilbert} (X : Split W.lab.equipment D.lab.equipment K)
    (U : Split K I V) (R : Split x.H V Y) (J₀ : Split W.lab.H I₀ Y) (J₁ : Split D.lab.H I₁ Y)
    (h₀ : ∀ B, R.left.pull B = J₀.left.pull (W.lab.split.left.pull B))
    (h₁ : ∀ B, R.left.pull B = J₁.left.pull (D.lab.split.left.pull B))
    (e₀ : ∀ B, J₀.left.pull (W.lab.split.right.pull B) = R.right.pull (U.left.pull (X.left.pull B)))
    (e₁ : ∀ B, J₁.left.pull (D.lab.split.right.pull B) = R.right.pull (U.left.pull (X.right.pull B)))
    (hw : StationWriterApart W) (hd : StationReaderApart D) (mask : Mask) (r : ScalarModel.Stations.Record)
    (V₀ V₁ : Fin k.s → ℝ → Unitary Y Y)
    (hV₀ : ∀ i, StationSolution (fun s => J₀.left.pull
      (stationWriterCommand a F basis hx W β hL i s)) 0 (V₀ i))
    (hV₁ : ∀ i, StationSolution (fun s => J₁.left.pull
      (∑ l, stationReaderCommand a F basis hx D β hL r mask (i,l) s)) T.finish (V₁ i))
include h₀ h₁ e₀ e₁ hw hd hV₀ hV₁ in
private theorem stationBandInstalledPremises (t u : ℝ) :
    let bandUnitary := fun j => (V₀ j t).trans (V₁ j u)
    (∀ i j : Fin k.s, i ≠ j →
      StationEquipmentApart R (unitaryOp (bandUnitary i)) (unitaryOp (bandUnitary j))) ∧
    (∀ (B : Op D.lab.equipment) (j : Fin k.s),
      (∀ l s, Commute (pullOp (stationCopyBattery D.lab L T.finish s) (D.programV mask r (j,l)))
        (D.lab.split.right.pull B)) →
      Commute (unitaryOp (bandUnitary j)) (R.right.pull (U.left.pull (X.right.pull B)))) := by
  have hWriterApart (i j : Fin k.s) (hij : i ≠ j) (s t : ℝ) :
      StationEquipmentApart R
        (J₀.left.pull (stationWriterCommand a F basis hx W β hL i s))
        (J₀.left.pull (stationWriterCommand a F basis hx W β hL j t)) := by
    apply StationEquipmentApart.idle _ x.o (Cutoffs.vacuumNorm x.D) J₀ R h₀
    apply StationEquipmentApart.command
    · exact (stationDateReturn a F basis hx W.lab S (P.z β.val) hL (2*W.σ)
        W.T (groupAt k i none) s).equipment
    · exact (stationDateReturn a F basis hx W.lab S (P.z β.val) hL (2*W.σ)
        W.T (groupAt k j none) t).equipment
    · exact hw i j hij s t
  exact stationBandDrivenPremises a F basis hx W.lab D β hL X U R J₀ J₁ h₀ h₁ e₀ e₁
    (stationWriterCommand a F basis hx W β hL) hWriterApart hd mask r V₀ V₁ hV₀ hV₁ t u

include h₀ h₁ e₀ e₁ hw hd hV₀ hV₁ in
theorem stationBandInstalled (t u : ℝ) (i : Fin k.s) (B : Op D.lab.equipment)
    (hLocal : ∀ j : Fin k.s, j ≠ i → ∀ l s,
      Commute (pullOp (stationCopyBattery D.lab L T.finish s) (D.programV mask r (j,l)))
        (D.lab.split.right.pull B)) :
    let test := U.left.pull (X.right.pull B)
    let word := fun j => unitaryOp (V₁ j u) * unitaryOp (V₀ j t)
    (Finset.univ : Finset (Fin k.s)).toList.foldl (fun E j => stationVacuum x R
      (sandwich (word j) (R.right.pull E))) test =
      stationVacuum x R (sandwich (word i) (R.right.pull test)) := by
  obtain ⟨hApart, hBandCommute⟩ :=
    stationBandInstalledPremises a F basis hx W D β hL X U R J₀ J₁ h₀ h₁ e₀ e₁ hw hd
      mask r V₀ V₁ hV₀ hV₁ t u
  exact stationBandMarginal R (fun j => (V₀ j t).trans (V₁ j u)) i (U.left.pull (X.right.pull B))
    (fun j hji => hApart i j hji.symm) (fun j hji => hBandCommute B j (hLocal j hji))

end QG.Scalar.Measurements.Stations
