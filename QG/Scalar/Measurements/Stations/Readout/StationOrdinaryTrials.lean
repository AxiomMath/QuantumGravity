import QG.Scalar.Measurements.Stations.Recovery.StationBranchRead
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryAccepted
import QG.Scalar.Measurements.Stations.Recovery.StationRecordedTrials
import QG.Scalar.Measurements.Stations.Recovery.StationRecordedLaw

/-! Use the common occupied instrument for the pilot law, all triples and every active mask. -/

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

open QG.Scalar.Records (conditionalModulus)

/-- The physical columns and the aligned readout are tested on the same
ordinary solutions. No conditioning on a positive observed probability is required. -/
theorem ordinaryTrials (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (y : B.idle.E) (hy : ‖y‖ = 1)
    (he : ∀ i r, T.authorized i r)
    (V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H)
    (p : ScalarModel.Stations.Record → ℝ) (hp : ∀ r : ↥T.records, 0 ≤ p r.val)
    (h₁ : ∑ r : ↥T.records, p r.val = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hWord : ∀ M, StationOrdinaryWord B.R T he V₀
      (B.writeDrive sh sectors basis hx) (B.readBand sh sectors basis hx M) (3*(W β).σ) ε)
    (hTest : ∀ M, StationDataTest B.R T (B.writeDrive sh sectors basis hx)
      (B.readBand sh sectors basis hx M) (3*(W β).σ) ε)
    (decode : TripleDecoders Installed E)
    (hDecode : ∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc)))
    (price : ↥T.records → ℝ) (good : ↥T.records → Prop) {ℓ t δ : ℝ}
    (hBudget :
      (∑ r : ↥T.records, p r.val * (if good r then stationBandLoss k.s (ε+2*price r) else 2)) + 3*ε ≤ ℓ ∧
      3*ε + (∑ r : ↥T.records, p r.val * (if good r then ε+4*price r+ε else 2)) + 3*ε ≤
        C * pilotDecay N (3/2))
    (hℓ : 0 ≤ ℓ) (hℓt : 2*ℓ ≤ t) (ht : 0 < t)
    (hroot : 32 * Real.sqrt ℓ ≤ t) (htδ : t ≤ δ)
    (hinfo : conditionalModulus (Module.finrank ℂ k.Message.E) t ≤ δ) :
    let pilot := fun i r j => V₀ i r j (T.arms i r).stop
    pilotRecordDistance T p (pilotCyclicWeight (pilotOrdinaryKernel T pilot he)) ≤ ε →
    (∀ (U : ℝ → Unitary Y Y) (V : Mask → ↥T.records → ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ j, B.writeDrive sh sectors basis hx j s) 0 U →
      (∀ M r, StationSolution (B.readerDrive sh sectors basis hx M r.val) T.finish (V M r)) →
      ∀ M, T.disk ∈ M →
      let J := fun r : ↥T.records =>
        stationOrdinaryTrial B.R T pilot r.val (V M r P.time) (U (3*(W β).σ))
      ∃ Z : ↥T.records → Between k.Message Y,
        (∀ X a b, ⟪a,Canonical.Stations.received Installed (W β) M X b⟫_ℂ =
          ∑ r, ⟪Z r a,B.R.right.pull (B.terminalRead sh sectors basis hx r X) (Z r b)⟫_ℂ) ∧
        ∃ η ≥ (0:ℝ), Fintype.card (↥T.records) * (2*η) ≤ ε ∧
          ∀ r a, ‖a‖ = 1 → ‖Z r a - J r (B.R.pair x.o (B.encoded a y))‖ ≤ η) →
    (∀ (U : ℝ → Unitary Y Y) (V : Mask → ↥T.records → ℝ → Unitary Y Y),
      StationSolution (fun s => ∑ j, B.writeDrive sh sectors basis hx j s) 0 U →
      (∀ M r, StationSolution (B.readerDrive sh sectors basis hx M r.val) T.finish (V M r)) →
      ∀ r, good r →
      ¬D.vetoed five r.val ∧ 0 ≤ price r ∧ Real.sqrt (2*(ε+2*price r)) ≤ 1 ∧
      ∃ Z : Mask → Unitary Y Y,
        (∀ M, B.RawAligned sh sectors basis hx M r (Z M) (Z five)) ∧
        (∀ M, B.Transfers M r.val r.property (Z M)) ∧
        ∀ M, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs,
          ‖V M r P.time (U (3*(W β).σ) v) - a • Z M v‖ ≤ price r) →
    (∀ ρ σ, Reduced (atPilot T (W β)) ρ σ → pilotRecordDistance T (T.probability σ) p ≤ 3*ε) ∧
    ∀ M : Mask, ∀ hd : T.disk ∈ M,
      (∃ K : Chronology Installed (W β) M, ∀ Q : Mask, ∀ hs : Q ⊆ M, ∀ hc : Q.card = 3,
        StationRows.decodedTrial A.layout (decode M Q hd hs hc) K.raw K.pull δ) ∧
      (∀ Q : Mask, Q ⊆ M → Q.card ≤ 2 →
        PrivateAccess (Canonical.Stations.received Installed (W β) M) (memoryAlgebra Installed Q) δ) ∧
      restrictedError (Canonical.Stations.received Installed (W β) M)
        (Canonical.Stations.received Installed (W β) five)
        (memoryAlgebra Installed M) (C*(N:ℝ)^(-3/2:ℝ)) := by
  intro pilot hDist hPhysical hPass
  obtain ⟨U,V,U₁,V₁,Φ,Ξ,hU,hV,hU₁,hV₁,hΦ,hΞ,hError,_⟩ :=
    B.ordinaryRecords sh sectors basis hx b₀ hb y hy he V₀ p hp h₁ hε hWord hDist
  have hMix (M : Mask) (hd : T.disk ∈ M) :
      ErrorLE (Canonical.Stations.received Installed (W β) M) (Ξ M).pull (3*ε) := by
    let J := fun r : ↥T.records =>
      stationOrdinaryTrial B.R T pilot r.val (V M r P.time) (U (3*(W β).σ))
    have hJ : IsChannel (B.trialRead sh sectors basis hx y J) := by
      obtain ⟨G,_,hG,_⟩ := hError M
      exact ⟨G,fun X => (hG X).1⟩
    obtain ⟨Z,hZ,η,hη,hBound,hClose⟩ := hPhysical U V hU hV M hd
    have hBranch := B.branchRead sh sectors basis hx M y J hJ Z hZ hη hClose
    obtain ⟨G,H,hGH,hPrice⟩ := Records.ErrorLE_triangle hBranch (hError M)
    exact ⟨G,H,hGH,hPrice.trans (by linarith only [hBound])⟩
  constructor
  · intro ρ σ hσ
    refine stationRecordedLaw Installed (W β) five p (Φ five) (Ξ five) ?_ (hΞ five)
      (hMix five (Finset.mem_univ _)) hσ
    intro r X Z hXZ
    apply operatorDiag
    intro v
    rw [hΦ,hΦ]
    unfold terminalRead
    rw [hXZ]
  · refine stationRecordedTrials Installed (W β) decode hDecode (fun r => p r.val)
      price good hp h₁ Φ Ξ hΞ hMix ?_ hBudget hℓ hℓt ht hroot htδ hinfo
    intro r hr
    obtain ⟨hGood,hPrice,hSmall,Z,hAlign,hTransfer,hPhase⟩ := hPass U V hU hV r hr
    exact B.ordinaryAccepted sh sectors basis hx b₀ hb y hy pilot hU hV hU₁ hV₁
      hε hPrice hSmall hTest r hGood Z hAlign hTransfer hPhase decode hDecode
      (fun M => Φ M r) (fun M => hΦ M r)

end StationSharpRows

end QG.Scalar.Measurements.Stations
