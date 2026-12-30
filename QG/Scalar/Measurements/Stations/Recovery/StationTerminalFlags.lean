import QG.Scalar.Measurements.Stations.Readout.StationReaderTelescope
import QG.Scalar.Measurements.Stations.Recovery.StationReceiverAccess
import QG.Scalar.Measurements.Stations.Writing.StationFlagPrefixSchedule

/-! Terminal flag slices and their agreement on the keys of a retained mask. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

local notation "ReaderColumns" =>
  stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

local instance : DecidableEq Row := Classical.decEq _

theorem terminal_flags (M : Mask) (r : Record) (hr : r ∈ T.records)
    (E₀ : Submodule ℂ Y.E) :
    let key := stationReaderFlagKey A.layout
    let out := fun _ : Row => stationReaderExit T.records M r
    let l := stationEnabledRows D M r hr
    let y := stationFlagPattern key l.get l.length
    let A₀ := fun q => B.J₁.left.pull (B.readLab.split.right.pull
      (stationFlagSlice ReaderColumns q (ket (stationSlotPattern B.reader key out q))))
    (∀ v ∈ E₀, A₀ (fun _ => true) (B.written v) = B.written v) →
      ∀ v ∈ E₀, A₀ y (B.received M r hr v) = B.received M r hr v := by
  intro key out l y A₀ hStart v hv
  have hn : l.Nodup := (stationEnabledRows_spec D M r hr).1.imp
    (fun h he => h.ne (congrArg (D.date r) he))
  let prefixAt (n : ℕ) := (l.take n).foldl (fun V i => V.trans (B.read M r i)) B.written
  have hStep (j : Fin l.length) :
      prefixAt (j.val+1) = (prefixAt j.val).trans (B.read M r (l.get j)) := by
    simp only [prefixAt, List.take_succ_eq_append_getElem j.isLt, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.get_eq_getElem]
  have hkey := stationReaderFlagKey_injective A.layout
  have hPrefix := stationFlagPrefix (ι := A.layout.Ports) x w B.reader key B.scale hkey out
    l.get hn.injective_get B.J₁ E₀ prefixAt
    (by simpa only [prefixAt, List.take_zero, List.foldl_nil] using hStart)
    (fun j => by
      let i := l.get j
      refine ⟨D.frame r i, A.layout.group i, _, B.readerReturn r i, B.readSharp M r i,
        B.readCut M r i, ⌊C*k.cols⌋₊, T.finish, D.date r i,
        stationBatteryBank_exchange (B.readExchange r i) hkey out, ?_⟩
      rw [hStep]
      rfl)
  have hEnd : prefixAt l.length = B.received M r hr := by
    simp only [prefixAt, List.take_length]
    rfl
  have hSupport := hPrefix.1 l.length le_rfl v hv
  rw [hEnd] at hSupport
  exact hSupport

end StationSharpRows

theorem stationTerminalFlags_match (D : Reader w S A T) (M : Mask) (r : Record)
    (hr : r ∈ T.records) (h : ¬D.vetoed five r) :
    let y := fun Q => let l := stationEnabledRows D Q r hr
      stationFlagPattern (stationReaderFlagKey A.layout) l.get l.length
    receiverFlags A.layout M (y M) = receiverFlags A.layout M (y five) := by
  intro y
  have hPilot : ¬T.vetoed r := fun hT => h (Or.inl hT)
  have hAllow (i : Row) : D.allow r i = true :=
    Bool.eq_true_of_not_eq_false (fun hi => h (Or.inr ⟨i, Finset.mem_univ _, hi⟩))
  have hMem (Q : Mask) (i : Row) :
      i ∈ stationEnabledRows D Q r hr ↔ i.2.1 ∈ Q :=
    ((stationEnabledRows_spec D Q r hr).2.1 i).trans
      ⟨fun hi => hi.2.1, fun hi => ⟨hPilot, hi, hAllow i, fun j _ _ => hAllow j⟩⟩
  have hFlag (Q : Mask) (i : Row) (hi : i.2.1 ∈ Q) :
      y Q (stationReaderFlagKey A.layout i) = false := by
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((hMem Q i).mpr hi)
    exact ite_eq_left ⟨j, j.isLt, congrArg (stationReaderFlagKey A.layout) hj⟩
  funext j
  by_cases hj : ∃ i ∈ M, ∃ s, j.2 = some (i,s)
  · rw [receiverFlags, receiverFlags, ite_eq_left hj, ite_eq_left hj]
    obtain ⟨q,hq,s,hs⟩ := hj
    let i : Row := (j.1,q,s)
    have hi : stationReaderFlagKey A.layout i = j := Prod.ext rfl hs.symm
    rw [← hi, hFlag M i hq, hFlag five i (Finset.mem_univ _)]
  · rw [receiverFlags, receiverFlags, ite_eq_right hj, ite_eq_right hj]

end QG.Scalar.Measurements.Stations
