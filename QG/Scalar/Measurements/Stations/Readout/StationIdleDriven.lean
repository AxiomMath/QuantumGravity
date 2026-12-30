import QG.Scalar.Measurements.Stations.Recovery.StationBandLocal
import QG.Scalar.Measurements.Stations.Writing.StationTrialChange

/-! The driven data and adaptive pilot act trivially on the idle algebra. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Logical" => StationRows.Logical k

open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs

/-- One reader drive per band of the installed masked instrument. -/
def readBand (M : Mask) (r : ↥T.records) (j : Fin k.s) (s : ℝ) : Op Y :=
  B.J₁.left.pull (∑ l, stationReaderCommand sh sectors basis hx Installed β B.scale r.val M (j,l) s)

/-- On the common split, the same idle can be used to test a single
record, the band copies and the complete adaptive instrument. -/
theorem ordinaryIdle (M : Mask) (r : ↥T.records)
    (pilot : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    {U V : ℝ → Unitary Y Y} {U₁ V₁ : Fin k.s → ℝ → Unitary Y Y}
    (hU : StationSolution (fun s => ∑ j, B.writeDrive sh sectors basis hx j s) 0 U)
    (hV : StationSolution (B.readerDrive sh sectors basis hx M r.val) T.finish V)
    (hU₁ : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U₁ j))
    (hV₁ : ∀ j, StationSolution (B.readBand sh sectors basis hx M r j) T.finish (V₁ j))
    (t u : ℝ) (X : Op B.idle) :
    let O := B.R.right.pull (B.U.right.pull X)
    Commute (unitaryOp (V u) * unitaryOp (U t)) O ∧
      (∀ j, Commute (unitaryOp (V₁ j u) * unitaryOp (U₁ j t)) O) ∧
      Commute (stationOrdinaryTrial B.R T pilot r.val (V u) (U t)) O := by
  intro O
  have hField (Z : Op x.H) : Commute O (B.R.left.pull Z) :=
    (Records.split_commute B.R Z _).symm
  have hStock (Z : Op B.stock) : Commute O (B.R.right.pull (B.U.left.pull Z)) :=
    stationPrefixIdle_commute (swapLegs B.R) (Records.split_commute B.U Z X).symm
  have hw (j : Fin k.s) (s : ℝ) : Commute (B.writeDrive sh sectors basis hx j s) O := by
    unfold writeDrive
    apply stationEquipmentLab_commute x.o (Cutoffs.vacuumNorm x.D) B.writeLab.split B.J₀
    · intro Z
      rw [← B.field₀ Z]
      exact hField Z
    · intro Z
      rw [← B.equip₀ Z]
      exact hStock _
  have hd (j : Fin k.s) (s : ℝ) : Commute (B.readBand sh sectors basis hx M r j s) O := by
    unfold readBand
    apply stationEquipmentLab_commute x.o (Cutoffs.vacuumNorm x.D) B.readLab.split B.J₁
    · intro Z
      rw [← B.field₁ Z]
      exact hField Z
    · intro Z
      rw [← B.equip₁ Z]
      exact hStock _
  have h₀ := hU.commutes O (fun s => Commute.sum_left _ _ O (fun j _ => hw j s)) t
  have h₁ := hV.commutes O (fun s => Commute.sum_left _ _ O (fun j _ => hd j s)) u
  refine ⟨h₁.mul_left h₀, fun j => ((hV₁ j).commutes O (hd j) u).mul_left
    ((hU₁ j).commutes O (hw j) t),?_⟩
  unfold stationOrdinaryTrial
  refine (h₁.mul_left ?_).mul_left h₀
  apply Commute.list_prod_left
  intro Z hZ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hZ
  exact (hField _).symm

end StationSharpRows

end QG.Scalar.Measurements.Stations
