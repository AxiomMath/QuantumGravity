import QG.Scalar.Measurements.Stations.Writing.StationBatterySupport
import QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeCuts
import QG.Scalar.Measurements.Stations.Writing.StationFlagPreserves
import QG.Scalar.Measurements.Stations.Writing.StationBatteryExchangeBank
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
import QG.Witness.MatrixEntries

/-! The common free spectrum and the two stock preparations before either pulse. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.Witness QG.Spectral QG.Recognition
open QG.Scalar.Records (postChannel postChannel_pull swapLegs split_commute)
open private stationIdle_wait from QG.Scalar.Measurements.Stations.Writing.StationBatteryBank
open private flagUpdate_eq from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeCuts

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
variable {L : ℝ} {N : ℕ} {k : Scale N} {Slot : Type} [Fintype Slot]

section Spectrum

variable {ι κ G : Type} [Fintype ι] [Fintype κ] [Fintype G]
  (x : Realized c) (D : StationBatteryData G Slot) (key : G → κ) (hL : 0 < L)

theorem stationBattery_diagonal :
    Diagonal (stationBatteryApparatus (ι := ι) x D key hL).A
      (stationEquipmentBasis ι κ G Slot) (fun p => c.hbar / L * stationEquipmentLevel D key p) :=
  basisDiagonal _ _

theorem stationBatteryIncoming_idle (t : ℝ)
    (z : (stationBatteryIncoming (ι := ι) x D key hL).idle.E) :
    (stationBatteryIncoming (ι := ι) x D key hL).spectrum.bounded (forward c.hbar t) z = z :=
  stationIdle_wait c t z

end Spectrum

/-- Insert the physical field blank beside the encoded logical input. -/
theorem stationInitializeStock {H : Hilbert} (lab : Apparatus x)
    (ρ : State x.H) (V : Iso H lab.equipment) :
    initializeStock lab (isometry V ∘ (partialExpectation (swapLegs lab.split) ρ).pull)
      ρ (isometry V) := by
  refine ⟨⟨postChannel (inclusionChannel V) (partialExpectation (swapLegs lab.split) ρ),
    fun B => ?_⟩, ⟨inclusionChannel V, fun B => (station_inclusion_pull V B).symm⟩, ?_⟩
  · rw [postChannel_pull, station_inclusion_pull]
    rfl
  intro X Y
  have h := (blankFresh (swapLegs lab.split) ρ).2 Y X
  change (partialExpectation (swapLegs lab.split) ρ).pull
    (lab.split.right.pull Y * lab.split.left.pull X) = _ at h
  rw [Function.comp_apply, (split_commute lab.split X Y).eq, h]
  ext v
  change V.toContinuousLinearMap.adjoint (ρ.read X • Y (V v)) =
    ρ.read X • V.toContinuousLinearMap.adjoint (Y (V v))
  rw [map_smul]

section ReaderStock

variable {A : StationRows.Layout k} {lab : Apparatus x}
  {R : Columns lab.equipment (StationRows.RegisterIndex A)}
  (B : FlagStock.Incoming (P := lab) R) (z : B.idle.E) (hz : ‖z‖ = 1)

include hz in
theorem stationIncoming_norm : ‖B.column 0 z‖ = 1 := by
  rw [FlagStock.Incoming.column, LinearIsometry.norm_map, LinearIsometry.norm_map, hz]

def stationReady : State lab.equipment := Density.pure (B.column 0 z) (stationIncoming_norm B z hz)

theorem stationReady_read (Y : Op lab.equipment) :
    (stationReady B z hz).read Y = ev (B.column 0 z) Y :=
  pureRead _ _ _

theorem stationReady_initial : StationRows.startsReady A lab R (stationReady B z hz) :=
  ⟨B.embed z, (B.embed.norm_map z).trans hz, stationReady_read B z hz⟩

theorem stationReady_occupied {G : Type} [Fintype G] {key : G → A.Keys}
    {F : ∀ i, StationFlags.Flag lab R (key i) L} {E : ∀ i, StationFlags.Exit (F i)}
    (bank : FlagStock.Bank B key F E) (i : G) :
    (stationReady B z hz).read ((F i).split.left.pull
      (StationFlags.pointer (F i).incoming.vector)) = 1 := by
  have h := bank.occupied (fun _ => true) (fun _ _ => rfl) 0 z i
  rw [bank.incoming] at h
  change (F i).split.left.pull (StationFlags.pointer (F i).incoming.vector)
    (B.column 0 z) = B.column 0 z at h
  rw [stationReady_read, ev, h, inner_self_eq_norm_sq_to_K, stationIncoming_norm B z hz]
  simp

end ReaderStock

abbrev stationReaderFlagKey (A : StationRows.Layout k) (i : StationRows.Group k A.rows) :
    A.Keys := (i.1, some i.2)

theorem stationReaderFlagKey_injective (A : StationRows.Layout k) :
    Function.Injective (stationReaderFlagKey A) := by
  intro i j hij
  obtain ⟨e, he⟩ := Prod.mk.inj hij
  exact Prod.ext e (Option.some.inj he)

variable {hL : 0 < L} {cap : ℕ}

theorem StationBatteryExchange.writerCut {D : StationBatteryData (Fin k.s) Slot}
    {key : Fin k.s → Key k} {T : OscFrame w k.Ports} {I : Finset k.Ports} {j : Fin k.s}
    (X : StationBatteryExchange x D key hL T I j cap) :
    exchangeCut (stationBatteryApparatus x D key hL) T (stationBatteryColumns x D key hL)
      I (key j) cap X.cut := by
  refine ⟨X.cutSelf, X.cutBound, fun a b y v u => ?_⟩
  have hflag : @Function.update (Key k) (fun _ => Bool)
      (fun a b => Classical.propDecidable (a = b)) y (key j) (!y (key j)) =
      Function.update y (key j) (!y (key j)) := flagUpdate_eq _ _ y (key j)
  simpa only [X.sharpSpec a b y v u, hflag] using X.cutSpec a b y v u

theorem StationBatteryExchange.readerCut {A : StationRows.Layout k}
    {D : StationBatteryData (StationRows.Group k A.rows) Slot}
    {key : StationRows.Group k A.rows → A.Keys} {T : OscFrame w A.Ports}
    {I : Finset A.Ports} {i : StationRows.Group k A.rows}
    (X : StationBatteryExchange x D key hL T I i cap) :
    StationRows.exchangeCut A (stationBatteryApparatus x D key hL) T
      (stationBatteryColumns x D key hL) I (key i) cap X.cut := by
  refine ⟨X.cutSelf, X.cutBound, fun a b y v u => ?_⟩
  have hflag : @Function.update A.Keys (fun _ => Bool)
      (fun a b => Classical.propDecidable (a = b)) y (key i) (!y (key i)) =
      Function.update y (key i) (!y (key i)) := flagUpdate_eq _ _ y (key i)
  simpa only [X.sharpSpec a b y v u, hflag] using X.cutSpec a b y v u

end QG.Scalar.Measurements.Stations
