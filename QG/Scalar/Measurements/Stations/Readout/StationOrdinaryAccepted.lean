import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryRecords
import QG.Scalar.Measurements.Stations.Readout.StationFoldRaw
import QG.Scalar.Measurements.Stations.Recovery.StationDataSharp
import QG.Scalar.Measurements.Stations.Readout.StationPairPrivate

/-! Raw comparison, pair privacy and coherent correction for the same accepted record in every mask. -/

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

/-- An accepted record permits all active rows. The aligned word is
common to the raw comparison and the corrected triple tests. -/
theorem ordinaryAccepted (b₀ : ℕ → B.idle.E) (hb : Orthonormal ℂ b₀)
    (y : B.idle.E) (hy : ‖y‖ = 1)
    (pilot : ∀ i r, Fin (T.arms i r).P → Unitary x.H x.H)
    {U : ℝ → Unitary Y Y} {V : Mask → ↥T.records → ℝ → Unitary Y Y}
    {U₁ : Fin k.s → ℝ → Unitary Y Y} {V₁ : Mask → ↥T.records → Fin k.s → ℝ → Unitary Y Y}
    (hU : StationSolution (fun s => ∑ j, B.writeDrive sh sectors basis hx j s) 0 U)
    (hV : ∀ M r, StationSolution (B.readerDrive sh sectors basis hx M r.val) T.finish (V M r))
    (hU₁ : ∀ j, StationSolution (B.writeDrive sh sectors basis hx j) 0 (U₁ j))
    (hV₁ : ∀ M r j, StationSolution (B.readBand sh sectors basis hx M r j) T.finish (V₁ M r j))
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hSmall : Real.sqrt (2*(ε+2*δ)) ≤ 1)
    (hTest : ∀ M, StationDataTest B.R T (B.writeDrive sh sectors basis hx)
      (B.readBand sh sectors basis hx M) (3*(W β).σ) ε)
    (r : ↥T.records) (hPass : ¬D.vetoed five r.val)
    (Z : Mask → Unitary Y Y) (hAligned : ∀ M, B.RawAligned sh sectors basis hx M r (Z M) (Z five))
    (hTransfer : ∀ M, B.Transfers M r.val r.property (Z M))
    (hPhase : ∀ M, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ v ∈ B.inputs,
      ‖V M r P.time (U (3*(W β).σ) v) - a • Z M v‖ ≤ δ)
    (decode : TripleDecoders Installed E)
    (hDecode : ∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc)))
    (Φ : Mask → Channel k.Message (Installed).output) :
    let J := fun M j => unitaryOp (V₁ M r j P.time) * unitaryOp (U₁ j (3*(W β).σ))
    (∀ M X a b, ⟪a,(Φ M).pull X b⟫_ℂ = ⟪B.encoded a y,
      B.dataFold (J M) (B.terminalRead sh sectors basis hx r X) (B.encoded b y)⟫_ℂ) →
    (∀ M, restrictedError (Φ M).pull (Φ five).pull
      (memoryAlgebra Installed M) (ε+4*δ+ε)) ∧
    (∀ M Q, Q ⊆ M → Q.card ≤ 2 →
      StationPairPrivate (Φ M) (memoryAlgebra Installed Q) (2*stationBandLoss k.s (ε+2*δ))) ∧
    ∀ M Q, Q.card = 3 → Q ⊆ M → ∀ d : ReadDecoder Installed E M Q,
      StationBandDecoder d →
      let Λ := (Φ M).pull ∘ oneKraus ((Installed).record.right.pull (unitaryOp d.undo))
      BellError (Λ ∘ d.checked.message) (stationBandLoss k.s (ε+2*δ)) ∧
        ∀ ρ : State k.Message, (ρ.read (Λ d.checked.failed)).re ≤ stationBandLoss k.s (ε+2*δ) := by
  intro J hΦ
  let t := 3*(W β).σ
  let joint (M : Mask) := (U t).trans (V M r P.time)
  have hIdle (M : Mask) (X : Op B.idle) :=
    B.ordinaryIdle sh sectors basis hx M r pilot hU (hV M r) hU₁ (hV₁ M r) t P.time X
  have ht : P.time ∈ Set.Icc T.finish P.time := ⟨T.limits.2.1.le,le_rfl⟩
  constructor
  · have hRaw := B.foldRaw sh sectors basis hx b₀ hb r y hy T.finish P.time joint J Φ
      (fun M X => (hIdle M X).1) (fun M j X => (hIdle M X).2.1 j) hε
      (fun M => hTest M U (V M) U₁ (V₁ M) hU (hV M) hU₁ (hV₁ M) r P.time ht) hΦ
    exact fun M => hRaw M (Z M) (Z five) δ hδ (hAligned M) (hPhase M) (hPhase five)
  constructor
  · intro M Q hQM hQ
    obtain ⟨F⟩ := stationColumnFactor_exists (Installed).ports (stationPairIndex A.layout Q)
    obtain ⟨Γ,hΓ,hProd⟩ := B.pairFactor sh sectors basis hx y hy M Q F r U₁ (V₁ M r)
      hU₁ (hV₁ M r) t P.time
    obtain ⟨Ψ,hClose,hΨ⟩ := B.pairComparison b₀ hb y hy Q F P.time (joint M) (Z M) (J M)
      (fun X => (hIdle M X).1) (fun j X => (hIdle M X).2.1 j) hε hδ
      (hTest M U (V M) U₁ (V₁ M) hU (hV M) hU₁ (hV₁ M) r P.time ht)
      (hPhase M) Γ hΓ
    have hRep := B.pairReplacement sh sectors basis hx y hy hQM hQ F r hPass
      (Z M) (Z five) (hAligned M) (hTransfer five) decode hDecode Ψ hΨ
    intro n
    exact B.pairPrivate sh sectors basis hx y r Q F (J M) (Φ M) Γ Ψ (hΦ M) hΓ
      (by positivity) hSmall hClose hRep hProd
  intro M Q hQ hM d R
  have hEnabled : ¬D.vetoed M r.val := by
    rintro (h | ⟨i,_,hi⟩)
    · exact hPass (Or.inl h)
    · exact hPass (Or.inr ⟨i,Finset.mem_univ _,hi⟩)
  refine B.bandRecovery sh sectors basis hx y hy hQ hM R r hEnabled U₁ (V₁ M r)
    hU₁ (hV₁ M r) t P.time (Z M) (hTransfer M) (by positivity) hSmall (Φ M).pull ?_ (hΦ M)
  intro u v hu hv hu' hv' X hX
  obtain ⟨a,ha,hClose⟩ := hPhase M
  exact (hTest M).sharp hU (hV M) hU₁ (hV₁ M) r ht (Z M) (a := a) ha hu hv
    (hClose _ hu') (hClose _ hv') X hX

end StationSharpRows

end QG.Scalar.Measurements.Stations
