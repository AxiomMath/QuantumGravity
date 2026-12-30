import QG.Scalar.Measurements.Stations.Readout.StationFoldComparison
import QG.Scalar.Measurements.Stations.Readout.StationIdleDriven
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryIdeal
import QG.Scalar.Measurements.Stations.Writing.StationDataUniform

/-! The same writer, band inputs and ideal record law for every mask. -/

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
    {e : Canonical.Background x} {b : ℝ} {χ : Test}
    {P : Prior e χ b Barriers.modes} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx
local notation "Logical" => StationRows.Logical k

/-- Assemble the complete ordinary instrument and its conditional channels at
the terminal date. Both writer evolutions are independent of every mask. -/
theorem ordinaryRecords (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (y : B.idle.E) (hy : ‖y‖ = 1)
    (he : ∀ i r, T.authorized i r)
    (V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H)
    (p : ScalarModel.Stations.Record → ℝ) (hp : ∀ r : ↥T.records, 0 ≤ p r.val)
    (h₁ : ∑ r : ↥T.records, p r.val = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hWord : ∀ M, StationOrdinaryWord B.R T he V₀
      (B.writeDrive sh sectors basis hx) (B.readBand sh sectors basis hx M) (3*(W β).σ) ε) :
    let pilot := fun i r j => V₀ i r j (T.arms i r).stop
    pilotRecordDistance T p (pilotCyclicWeight (pilotOrdinaryKernel T pilot he)) ≤ ε →
    ∃ (U : ℝ → Unitary Y Y) (V : Mask → ↥T.records → ℝ → Unitary Y Y)
      (U₁ : Fin k.s → ℝ → Unitary Y Y)
      (V₁ : Mask → ↥T.records → Fin k.s → ℝ → Unitary Y Y)
      (Φ : Mask → ↥T.records → Channel k.Message (Installed).output)
      (Ξ : Mask → Channel k.Message (Installed).output),
    StationSolution (fun s => ∑ j, B.writeDrive sh sectors basis hx j s) 0 U ∧
    (∀ M r, StationSolution (B.readerDrive sh sectors basis hx M r.val) T.finish (V M r)) ∧
    (∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U₁ j)) ∧
    (∀ M r j, StationSolution (B.readBand sh sectors basis hx M r j) T.finish (V₁ M r j)) ∧
    let A := fun M (r : ↥T.records) =>
      stationOrdinaryTrial B.R T pilot r.val (V M r P.time) (U (3*(W β).σ))
    let J := fun M r j => unitaryOp (V₁ M r j P.time) * unitaryOp (U₁ j (3*(W β).σ))
    (∀ M r X a b, ⟪a,(Φ M r).pull X b⟫_ℂ = ⟪B.encoded a y,
      B.dataFold (J M r) (B.terminalRead sh sectors basis hx r X) (B.encoded b y)⟫_ℂ) ∧
    (∀ M X, (Ξ M).pull X = ∑ r, (p r.val : ℂ) • (Φ M r).pull X) ∧
    (∀ M, ErrorLE (B.trialRead sh sectors basis hx y (A M)) (Ξ M).pull (ε+ε)) ∧
    ∀ M z, ‖z‖ = 1 →
      ∑ r : ↥T.records, |‖A M r (B.R.pair x.o z)‖^2 - p r.val| ≤ ε+ε := by
  intro pilot hDist
  choose U V U₁ V₁ hU hV hU₁ hV₁ hApprox using fun M => (hWord M).ideal p hDist
  let t := 3*(W β).σ
  let A := fun M (r : ↥T.records) =>
    stationOrdinaryTrial B.R T pilot r.val (V M r P.time) (U five t)
  let J := fun M r j => unitaryOp (V₁ M r j P.time) * unitaryOp (U₁ five j t)
  have hJoint (M : Mask) :
      (∀ F : ↥T.records → Op B.rest, (∀ r, ‖F r‖ ≤ 1) →
        ‖(∑ r, stationVacuum x B.R (sandwich (A M r) (B.R.right.pull (F r)))) -
          (∑ r, p r.val • B.dataFold (J M r) (F r))‖ ≤ ε+ε) ∧
      ∀ z, ‖z‖ = 1 → ∑ r : ↥T.records, |‖A M r (B.R.pair x.o z)‖^2 - p r.val| ≤ ε+ε := by
    have h := hApprox M (fun _ => P.time) (fun _ => ⟨T.limits.2.1.le,le_rfl⟩)
    have hSame : U₁ M = U₁ five := funext fun j => (hU₁ M j).unique (hU₁ five j)
    rw [(hU M).unique (hU five),hSame] at h
    exact h
  have hIdle (M : Mask) (r : ↥T.records) (X : Op B.idle) :=
    B.ordinaryIdle sh sectors basis hx M r pilot (hU five) (hV M r)
      (hU₁ five) (hV₁ M r) t P.time X
  choose Φ Ξ hΦ hΞ hError using fun M =>
    B.foldComparison sh sectors basis hx b₀ hb y hy pilot he (U five t)
      (fun r => V M r P.time) (fun j => U₁ five j t) (fun r j => V₁ M r j P.time)
      (fun r => p r.val) hp h₁ (add_nonneg hε hε) (fun r X => (hIdle M r X).2.2)
      (fun r j X => (hIdle M r X).2.1 j) (hJoint M).1
  exact ⟨U five,V,U₁ five,V₁,Φ,Ξ,hU five,hV,hU₁ five,hV₁,hΦ,hΞ,hError,
    fun M => (hJoint M).2⟩

end StationSharpRows

end QG.Scalar.Measurements.Stations
