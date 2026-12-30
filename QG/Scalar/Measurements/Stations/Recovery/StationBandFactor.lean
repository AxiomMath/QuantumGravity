import QG.Scalar.Measurements.Stations.Recovery.StationBandCalibrated
import QG.Scalar.Measurements.Stations.Recovery.StationBandChannelFold
import QG.Scalar.Measurements.Stations.Recovery.StationBandDiagonal
import QG.Scalar.Measurements.Stations.Recovery.StationBandEntries

/-! Exact logical factorization of the vacuum data fold on the occupied writer stock. -/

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

open private stationBandDrivenPremises from QG.Scalar.Measurements.Stations.Recovery.StationBandInstalled
open private stationCalibratedProgramLocal from QG.Scalar.Measurements.Stations.Recovery.StationBandCalibrated
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-- A product of band-local equipment tests has the product of its
one-band entries with every other logical input fixed at zero. -/
theorem bandProductEntry (y : B.idle.E) (hy : ‖y‖ = 1) (M : Mask)
    (r : ↥T.records) (U V : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (hV : ∀ j, StationSolution (fun s => B.J₁.left.pull (∑ l, stationReaderCommand sh sectors
      basis hx Installed β B.scale r.val M (j,l) s)) T.finish (V j))
    (t u : ℝ) (unit : Fin k.s → Op B.readLab.equipment)
    (hProgram : ∀ j m, m ≠ j → ∀ l s,
      Commute (pullOp (stationCopyBattery B.readLab L T.finish s)
        ((Installed).programV M r.val (m,l))) (B.readLab.split.right.pull (unit j)))
    (hSingle : ∀ j, B.BandLocal j (stationVacuum x B.R (sandwich
      (unitaryOp (V j u) * unitaryOp (U j t))
      (B.R.right.pull (B.U.left.pull (B.X.right.pull (unit j)))))))
    (i h : k.Places → Shares.String k.s) :
    let order := (Finset.univ : Finset (Fin k.s)).toList
    let fold := fun Z => order.foldl (fun F j => stationVacuum x B.R
      (sandwich (unitaryOp (V j u) * unitaryOp (U j t)) (B.R.right.pull F)))
        (B.U.left.pull (B.X.right.pull Z))
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    ⟪B.innerInput y (ket i),fold (order.map unit).prod (B.innerInput y (ket h))⟫_ℂ =
      ∏ j, ⟪B.innerInput y (ket (embed j (e i j))),fold (unit j)
        (B.innerInput y (ket (embed j (e h j))))⟫_ℂ := by
  intro order' fold e embed
  let cmd (j : Fin k.s) := stationOrdinaryCommand B.writeLab L 0 (2*(W β).σ) (W β).h
    (B.writeExchange j).cut (fun s => (B.writeReturn sh sectors basis hx j s).identify) True
  have hWrite := B.writerApart sh sectors basis hx
  have hRead := stationCalibratedReader_apart D W sh sectors basis hx B.scale B.energy B.nonneg B.bound
  obtain ⟨hApart,hCommute⟩ := stationBandDrivenPremises sh sectors basis hx B.writeLab
    Installed β B.scale B.X B.U B.R B.J₀ B.J₁ B.field₀ B.field₁
    (fun X => (B.equip₀ X).symm) (fun X => (B.equip₁ X).symm) cmd
    (fun j m hjm s => (hWrite j m hjm s).1) hRead M r.val U V hU hV t u
  let order := (Finset.univ : Finset (Fin k.s)).toList
  let word (j : Fin k.s) := (U j t).trans (V j u)
  let step (F : Op B.rest) (j : Fin k.s) :=
    stationVacuum x B.R (sandwich (unitaryOp (word j)) (B.R.right.pull F))
  let read (j : Fin k.s) := B.U.left.pull (B.X.right.pull (unit j))
  let single (j : Fin k.s) := step (read j) j
  have hLocal (j m : Fin k.s) (hjm : j ≠ m) :
      Commute (unitaryOp (word m)) (B.R.right.pull (read j)) := by
    apply hCommute (unit j) m
    exact hProgram j m hjm.symm
  have hProd (l : List (Fin k.s)) :
      B.U.left.pull (B.X.right.pull (l.map unit).prod) = (l.map read).prod := by
    induction l with
    | nil => exact (congrArg B.U.left.pull B.X.right.total).trans B.U.left.total
    | cons j l ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [← ih]
      change B.U.left.pull ((swapLegs B.X).left.pull (unit j * (l.map unit).prod)) =
        B.U.left.pull ((swapLegs B.X).left.pull (unit j)) *
          B.U.left.pull ((swapLegs B.X).left.pull (l.map unit).prod)
      rw [stationLeft_mul,stationLeft_mul]
  have hFull : order.foldl step (B.U.left.pull (B.X.right.pull (order.map unit).prod)) =
      (order.map single).prod := by
    rw [hProd order]
    exact stationBandProductIdentity B.R word read hApart hLocal order (Finset.nodup_toList _)
  have hOne (j : Fin k.s) : order.foldl step (read j) = single j :=
    stationBandMarginal B.R word j (read j) (fun m h => hApart j m h.symm)
      (fun m h => hLocal j m h.symm)
  have hBand (j : Fin k.s) : B.BandLocal j (single j) :=
    hSingle j
  obtain ⟨f,hf⟩ := B.bandDiagonal y single hBand
  obtain ⟨h₁,h₂⟩ := B.bandEntries y hy single hBand f hf
  change ⟪B.innerInput y (ket i), (order.foldl step (B.U.left.pull
    (B.X.right.pull (order.map unit).prod))) (B.innerInput y (ket h))⟫_ℂ = _
  rw [hFull,B.bandCompression y single f h₁ h₂ i h]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact congrArg (fun X : Op B.rest => ⟪B.innerInput y (ket (embed j (e i j))),
    X (B.innerInput y (ket (embed j (e h j))))⟫_ℂ) (hOne j).symm

/-- Each logical matrix entry is the product of entries obtained by varying one
band at a time, leaving all the other logical inputs at zero. -/
theorem bandFactor (y : B.idle.E) (hy : ‖y‖ = 1) {M Q : Mask}
    {d : ReadDecoder Installed E M Q} (R : StationBandDecoder d)
    (r : ↥T.records) (U V : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (hV : ∀ j, StationSolution (fun s => B.J₁.left.pull (∑ l, stationReaderCommand sh sectors
      basis hx Installed β B.scale r.val M (j,l) s)) T.finish (V j))
    (t u : ℝ) :
    ∃ Ψ : Channel Logical Logical,
      (∀ (X : Op Logical) (z v : (StationRows.Logical k).E), ⟪z,Ψ.pull X v⟫_ℂ =
        ⟪B.innerInput y z, ((Finset.univ : Finset (Fin k.s)).toList.foldl
          (fun F j => stationVacuum x B.R
            (sandwich (unitaryOp (V j u) * unitaryOp (U j t)) (B.R.right.pull F)))
          (B.U.left.pull (B.X.right.pull (R.test X)))) (B.innerInput y v)⟫_ℂ) ∧
      let e := stationBandBits k
      let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
      ∀ i h a b : k.Places → Shares.String k.s,
        ⟪ket i, Ψ.pull (mu a b) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (embed j (e i j)), Ψ.pull (stationLogicalUnit e j (e a j) (e b j))
            (ket (embed j (e h j)))⟫_ℂ := by
  obtain ⟨Ψ,hΨ⟩ := B.bandChannelFold sh sectors basis hx y hy R (fun j => U j t) (fun j => V j u)
  refine ⟨Ψ,hΨ,?_⟩
  intro e embed i h a b
  let unit (j : Fin k.s) := R.unit j (e a j) (e b j)
  have hProgram := fun j => stationCalibratedProgramLocal sh sectors basis hx D B.scale W
    B.energy B.nonneg B.bound M r.val j (unit j) (R.product.2 j _ _)
  have hSingle := fun j => B.bandLocal sh sectors basis hx M r j (U j) (V j) (hU j) (hV j)
    (unit j) (R.product.2 j _ _) t u
  simp only [hΨ]
  rw [R.product.1 a b]
  exact B.bandProductEntry sh sectors basis hx y hy M r U V hU hV t u unit hProgram hSingle i h

end StationSharpRows

end QG.Scalar.Measurements.Stations
