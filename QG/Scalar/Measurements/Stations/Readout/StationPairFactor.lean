import QG.Scalar.Measurements.Stations.Readout.StationPairWait
import QG.Scalar.Measurements.Stations.Recovery.StationBandFactor
import QG.Scalar.Measurements.Stations.Readout.StationFoldComparison

/-! The ordinary pair output factors on full number and flag matrix units. -/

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

local notation "ReaderColumns" => stationEquipmentColumns A.layout.Ports A.layout.Keys
  (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
local notation "PairOut[" Q "]" => StationCountRegister (Fin k.s → StationPairLabel A.layout Q)
local notation "PairFactor[" Q "]" => StationColumnFactor ReaderColumns (stationPairIndex A.layout Q)
open QG.Scalar.Records (postChannel postChannel_pull)

open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

/-- The selected number and flag registers are read after the actual terminal wait. -/
def pairStock (Q : Mask) (F : PairFactor[Q]) (u : ℝ) : Channel B.stock PairOut[Q] :=
  let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(u-T.finish))
  postChannel B.X.right (postChannel (Witness.rotation wait) F.split.left)

theorem pairStock_pull (Q : Mask) (F : PairFactor[Q]) (u : ℝ) (X : Op PairOut[Q]) :
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(u-T.finish))
    (B.pairStock Q F u).pull X = B.X.right.pull (pullOp wait (F.split.left.pull X)) := by
  simp only [pairStock, postChannel_pull, rotationPull]

private theorem pairStock_units (Q : Mask) (F : PairFactor[Q]) (u : ℝ)
    (a b : Fin k.s → StationPairLabel A.layout Q) :
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(u-T.finish))
    let test := fun X => pullOp wait (F.split.left.pull X)
    test (outer (stationCountBasis _ a) (stationCountBasis _ b)) =
      ((Finset.univ : Finset (Fin k.s)).toList.map fun j =>
        test (stationPairUnit j (a j) (b j))).prod := by
  intro wait test
  have hMul (X Z : Op PairOut[Q]) : test (X * Z) = test X * test Z := by
    dsimp only [test]
    rw [← stationLeft_mul]
    apply ContinuousLinearMap.ext
    intro v
    change wait.symm (F.split.left.pull X (F.split.left.pull Z (wait v))) =
      wait.symm (F.split.left.pull X (wait (wait.symm (F.split.left.pull Z (wait v)))))
    rw [wait.apply_symm_apply]
  rw [← stationPairUnits a b]
  induction (Finset.univ : Finset (Fin k.s)).toList with
  | nil => simp only [List.map_nil,List.prod_nil,test,Channel.total,unitPull]
  | cons j l ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,hMul,ih]

/-- On the full logical input the pair channel is a product, before the
outer encoding. The off-diagonal flag entries retain their clock phases. -/
theorem pairFactor (y : B.idle.E) (hy : ‖y‖ = 1) (M Q : Mask) (F : PairFactor[Q])
    (r : ↥T.records) (U V : Fin k.s → ℝ → Unitary Y Y)
    (hU : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U j))
    (hV : ∀ j, StationSolution (fun s => B.J₁.left.pull (∑ l, stationReaderCommand sh sectors
      basis hx Installed β B.scale r.val M (j,l) s)) T.finish (V j))
    (t u : ℝ) :
    let J := fun j => unitaryOp (V j u) * unitaryOp (U j t)
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    ∃ Φ : Channel Logical PairOut[Q],
      (∀ X v z, ⟪v,Φ.pull X z⟫_ℂ = ⟪B.innerInput y v,
        B.dataFold J (B.U.left.pull ((B.pairStock Q F u).pull X)) (B.innerInput y z)⟫_ℂ) ∧
      ∀ a b : Fin k.s → StationPairLabel A.layout Q, ∀ i h : k.Places → Shares.String k.s,
        ⟪ket i,Φ.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) (ket h)⟫_ℂ =
          ∏ j, ⟪ket (embed j (e i j)),Φ.pull (stationPairUnit j (a j) (b j))
            (ket (embed j (e h j)))⟫_ℂ := by
  intro J e embed
  obtain ⟨Φ,hΦ⟩ := B.vacuumFold (B.logicalInput y hy)
    (postChannel B.U.left (B.pairStock Q F u)) (fun j => U j t) (fun j => V j u)
  refine ⟨Φ,hΦ,?_⟩
  intro a b i h
  let clock := L*(u-T.finish)
  let wait := Oscillator.waitUnitary c.hbar B.readLab.A clock
  let unit (j : Fin k.s) := pullOp wait (F.split.left.pull (stationPairUnit j (a j) (b j)))
  have hProgram (j m : Fin k.s) (hm : m ≠ j) (l : Fin 5 × Fin A.layout.rows) (s : ℝ) :
      Commute (pullOp (stationCopyBattery B.readLab L T.finish s)
        ((Installed).programV M r.val (m,l))) (B.readLab.split.right.pull (unit j)) :=
    stationPairWait_program A.layout Q F j (a j) (b j) clock (i := (m,l)) hm
      (B.readExchange r.val (m,l)) (stationReaderExit T.records M r.val) T.finish s
  have hSingle := fun j => B.bandLocalTags sh sectors basis hx M r j (U j) (V j)
    (hU j) (hV j) (unit j)
    (stationPairWait_tag x A.layout Q B.reader B.scale F j (a j) (b j) clock) t u
  simp only [hΦ,postChannel_pull,pairStock_pull]
  have hUnits := B.pairStock_units Q F u a b
  dsimp only at hUnits
  erw [hUnits]
  exact B.bandProductEntry sh sectors basis hx y hy M r U V hU hV t u unit hProgram hSingle i h

end StationSharpRows

end QG.Scalar.Measurements.Stations
