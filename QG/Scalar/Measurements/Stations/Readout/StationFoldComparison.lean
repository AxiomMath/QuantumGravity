import QG.Scalar.Measurements.Stations.Readout.StationIdleFold
import QG.Scalar.Measurements.Stations.Recovery.StationBandChannelFold
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryChannel
import QG.Scalar.Measurements.Stations.Recovery.StationWeightedRead

/-! The adaptive receiver and the independent-band instrument on the same equipment. -/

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

open QG.Scalar.Records (postChannel postChannel_pull)

/-- Read the full public record and the reader stock at the terminal date. -/
def terminalRead (r : ↥T.records) (X : Op (Installed).output) : Op B.rest :=
  let u := Oscillator.waitUnitary c.hbar B.readLab.A (L*(P.time-T.finish))
  B.U.left.pull (B.X.right.pull (pullOp u ((Installed).blockRead X r)))

/-- The joint interaction-picture word, with the vacuum and both stocks inserted once. -/
def trialRead (y : B.idle.E) (J : ↥T.records → Op Y) : Pull k.Message (Installed).output :=
  let V : Iso k.Message Logical := tensorRegisterIso E.outer
  fun X => sandwich ((B.innerInput y).comp V.toContinuousLinearMap)
    (∑ r, stationVacuum x B.R (sandwich (J r)
      (B.R.right.pull (B.terminalRead sh sectors basis hx r X))))

theorem trialRead_entry (y : B.idle.E) (J : ↥T.records → Op Y)
    (X : Op (Installed).output) (a b : k.Message.E) :
    ⟪a,B.trialRead sh sectors basis hx y J X b⟫_ℂ =
      ∑ r, ⟪B.encoded a y,stationVacuum x B.R (sandwich (J r)
        (B.R.right.pull (B.terminalRead sh sectors basis hx r X))) (B.encoded b y)⟫_ℂ := by
  rw [trialRead,sandwichEntry,sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    B.innerInput_outer]

/-- Each band acts on its own vacuum while sharing the stock and idle. -/
def dataFold (J : Fin k.s → Op Y) (F : Op B.rest) : Op B.rest :=
  (Finset.univ : Finset (Fin k.s)).toList.foldl
    (fun X j => stationVacuum x B.R (sandwich (J j) (B.R.right.pull X))) F

/-- The single operator estimate on the countable idle controls the complete
error for the adaptive readout, including records of zero ideal probability. -/
theorem foldComparison (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (y : B.idle.E) (hy : ‖y‖ = 1)
    (pilot : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    (he : ∀ i r, T.authorized i r)
    (U : Unitary Y Y) (V : ↥T.records → Unitary Y Y)
    (U₁ : Fin k.s → Unitary Y Y) (V₁ : ↥T.records → Fin k.s → Unitary Y Y)
    (p : ↥T.records → ℝ) (hp : ∀ r, 0 ≤ p r) (h₁ : ∑ r, p r = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let A := fun r : ↥T.records => stationOrdinaryTrial B.R T pilot r.val (V r) U
    let J := fun r j => unitaryOp (V₁ r j) * unitaryOp (U₁ j)
    (∀ r X, Commute (A r) (B.R.right.pull (B.U.right.pull X))) →
    (∀ r j X, Commute (J r j) (B.R.right.pull (B.U.right.pull X))) →
    (∀ F : ↥T.records → Op B.rest, (∀ r, ‖F r‖ ≤ 1) →
      ‖(∑ r, stationVacuum x B.R (sandwich (A r) (B.R.right.pull (F r)))) -
        (∑ r, p r • B.dataFold (J r) (F r))‖ ≤ ε) →
    ∃ (Φ : ↥T.records → Channel k.Message (Installed).output)
      (Ξ : Channel k.Message (Installed).output),
      (∀ r X a b, ⟪a,(Φ r).pull X b⟫_ℂ = ⟪B.encoded a y,
        B.dataFold (J r) (B.terminalRead sh sectors basis hx r X) (B.encoded b y)⟫_ℂ) ∧
      (∀ X, Ξ.pull X = ∑ r, (p r : ℂ) • (Φ r).pull X) ∧
      ErrorLE (B.trialRead sh sectors basis hx y A) Ξ.pull ε := by
  intro A J hA hJ hOp
  obtain ⟨I,F,hI,hF⟩ := B.stockMaps sh sectors basis hx T.finish P.time
  let input := (stationStockInsert B.U y hy).comp I
  have hInput (a : k.Message.E) : input a = B.encoded a y := hI a y
  let read (r : ↥T.records) := postChannel B.U.left (F r)
  have hRead (r : ↥T.records) (X : Op (Installed).output) :
      (read r).pull X = B.terminalRead sh sectors basis hx r X := by
    rw [show (read r).pull X = B.U.left.pull ((F r).pull X) from rfl,hF]
    rfl
  obtain ⟨Ω,hΩ⟩ := stationOrdinaryChannel B.R T pilot he U V input read
  let actual := B.trialRead sh sectors basis hx y A
  have hActual : IsChannel actual := by
    refine ⟨Ω,fun X => ?_⟩
    apply operatorDiag
    intro a
    rw [hΩ]
    simp only [actual,B.trialRead_entry,hInput,hRead,A]
  choose Φ hΦ using fun r => B.vacuumFold input (read r) U₁ (V₁ r)
  have hEntry (r : ↥T.records) (X : Op (Installed).output) (a b : k.Message.E) :
      ⟪a,(Φ r).pull X b⟫_ℂ = ⟪B.encoded a y,
        B.dataFold (J r) (B.terminalRead sh sectors basis hx r X) (B.encoded b y)⟫_ℂ := by
    rw [hΦ,hInput,hInput,hRead]
    rfl
  obtain ⟨Ξ,hΞ⟩ := stationWeightedChannel p hp h₁ Φ
  refine ⟨Φ,Ξ,hEntry,hΞ,?_⟩
  refine stationIdleFold B.R B.U b₀ hb y hy I F A J p hA hJ hε hActual
    ⟨Ξ,fun _ => rfl⟩ hOp ?_ ?_
  · intro X a b
    rw [trialRead_entry]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [hI,hI,hF]
    rfl
  · intro X a b
    rw [hΞ,sum_apply,inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    rw [smul_apply,inner_smul_right,hEntry,hI,hI,hF,← Complex.coe_smul,smul_apply,inner_smul_right]
    rfl

end StationSharpRows

end QG.Scalar.Measurements.Stations
