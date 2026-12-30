import QG.Scalar.Measurements.Stations.Readout.StationPairFactor
import QG.Scalar.Measurements.Stations.Readout.StationFoldRaw

/-! Complete comparison on the logical input for the waited pair channel. -/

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

open QG.Scalar.Records (ErrorLE_symm ErrorLE_triangle)

/-- The same ordinary joint word approximates every pair readout,
before outer encoding and uniformly on reference extensions. -/
theorem pairComparison (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (y : B.idle.E) (hy : ‖y‖ = 1) (Q : Mask) (F : PairFactor[Q]) (u : ℝ)
    (joint V : Unitary Y Y) (band : Fin k.s → Op Y)
    (hJ : ∀ X, Commute (unitaryOp joint) (B.R.right.pull (B.U.right.pull X)))
    (hB : ∀ j X, Commute (band j) (B.R.right.pull (B.U.right.pull X)))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hOp : ∀ X, ‖X‖ ≤ 1 →
      ‖stationVacuum x B.R (sandwich (unitaryOp joint) (B.R.right.pull X)) -
        B.dataFold band X‖ ≤ ε)
    (hPhase : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs, ‖joint v - a • V v‖ ≤ δ)
    (Φ : Channel Logical PairOut[Q])
    (hΦ : ∀ X v z, ⟪v,Φ.pull X z⟫_ℂ = ⟪B.innerInput y v,
      B.dataFold band (B.U.left.pull ((B.pairStock Q F u).pull X)) (B.innerInput y z)⟫_ℂ) :
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(u-T.finish))
    let f := fun z => B.R.pair x.o (B.innerInput y z)
    ∃ Ψ : Channel Logical PairOut[Q], ErrorLE Φ.pull Ψ.pull (ε+2*δ) ∧
      ∀ X v z, ⟪v,Ψ.pull X z⟫_ℂ =
        ⟪V (f v), B.R.right.pull (B.U.left.pull (B.X.right.pull
          (pullOp wait (F.split.left.pull X)))) (V (f z))⟫_ℂ := by
  intro wait f
  let read := B.pairStock Q F u
  let post := postChannel B.R.right (postChannel B.U.left read)
  let start := (stationStockInsert (swapLegs B.R) x.o (Cutoffs.vacuumNorm x.D)).comp
    (B.logicalInput y hy)
  let column (D : Unitary Y Y) := D.toLinearIsometry.comp start
  let raw (D : Unitary Y Y) := process post (column D)
  have hEntry (D : Unitary Y Y) (X : Op PairOut[Q]) (v z : (StationRows.Logical k).E) :
      ⟪v,(raw D).pull X z⟫_ℂ =
        ⟪D (f v),B.R.right.pull (B.U.left.pull (read.pull X)) (D (f z))⟫_ℂ := by
    change ⟪v,sandwich (column D).toContinuousLinearMap (post.pull X) z⟫_ℂ = _
    rw [sandwichEntry]
    rfl
  have hFold : ErrorLE (raw joint).pull Φ.pull ε := by
    refine stationIdleFold (ι := Unit) B.R B.U b₀ hb y hy B.logicalStock
      (fun _ => read) (fun _ => unitaryOp joint) (fun _ => band) (fun _ => 1)
      (fun _ => hJ) (fun _ => hB) hε ⟨raw joint, fun _ => rfl⟩ ⟨Φ, fun _ => rfl⟩ ?_ ?_ ?_
    · intro X hX
      simp only [Fintype.sum_unique, one_smul]
      exact hOp _ (hX _)
    · intro X v z
      rw [Fintype.sum_unique, hEntry]
      dsimp only
      unfold stationVacuum
      rw [sandwichEntry (pairWith (swapLegs B.R) x.o),sandwichEntry (unitaryOp joint)]
      rfl
    · intro X v z
      rw [Fintype.sum_unique]
      dsimp only
      rw [one_smul]
      exact hΦ X v z
  have hNear : ErrorLE (raw joint).pull (raw V).pull (2*δ) := by
    obtain ⟨a,ha,hMove⟩ := hPhase
    refine stationPhaseDistance post (column joint) (column V) hδ ⟨a,ha,fun z hz => ?_⟩
    exact hMove _ (B.innerInput_unit y hy z hz).2
  refine ⟨raw V,ErrorLE_triangle (ErrorLE_symm hFold) hNear,fun X v z => ?_⟩
  rw [hEntry]
  unfold read
  rw [B.pairStock_pull]

end StationSharpRows

end QG.Scalar.Measurements.Stations
