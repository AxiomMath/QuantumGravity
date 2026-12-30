import QG.Scalar.Measurements.Stations.Pulses.StationCubicCount
import QG.Scalar.Measurements.Stations.Recovery.StationWorkspace
import QG.Scalar.Measurements.Stations.Writing.PilotSpace

/-! One design constant pays for every stop, the message and all records. -/

noncomputable section
open Set Module
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open private readerRecords_nonempty from QG.Scalar.Measurements.Stations.Recovery.StationReceiverSpace

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {L C R : ℝ}

private theorem receiver_bits (A : Slots P k) (T : PilotPlan w P N L C) :
    log2 (stationReceiverCard A T) = log2 T.records.card + 5 +
      log2 (Nat.card (StationReceiverLabels A C)) := by
  have hm : Nat.card Mask = 2^5 := by
    simp [Mask, Nat.card_eq_fintype_card]
  let : Finite {n : A.layout.Ports → ℕ //
      StationOccupation A.layout.group (fun _ => ⌊C*k.cols⌋₊) n} :=
    stationOccupation_finite _ _ (fun i => stationReaderGroups_cover (A := A) i)
  let : Nonempty (StationReceiverLabels A C) :=
    ⟨(⟨0,stationOccupation_zero _ _⟩,⟨fun _ => true,fun _ _ => rfl⟩)⟩
  have hr : (0:ℝ) < T.records.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr (readerRecords_nonempty T))
  have ha : (0:ℝ) < Nat.card (StationReceiverLabels A C) :=
    Nat.cast_pos.mpr Finite.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [stationReceiverCard_eq, hm, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold log2
  rw [Real.log_mul hr.ne' (by positivity), Real.log_mul (by positivity) ha.ne', Real.log_pow]
  push_cast
  field_simp
  ring

/-- The count includes the entire mask union and a full message
factor for the Schmidt slices after the last partial read. -/
theorem station_space_threshold (P : Prior e χ b H) (hR : 0 < R) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {k : Scale N} (A : Slots P k),
      17 ≤ N → (k.level:ℝ) ≤ C → (A.layout.rows:ℝ) ≤ R*N →
      (k.cols:ℝ)*k.s ≤ R*(N:ℝ)^2 →
      log2 (stationWriterCard k C) ≤ C*(N:ℝ)^3 ∧
      ∀ {L : ℝ} (T : PilotPlan w P N L C),
        log2 (stationReceiverCard A T) + log2 (Fintype.card k.Data) ≤ C*(N:ℝ)^3 := by
  obtain ⟨C₁,h₁,hcount⟩ := stationBank_budget (P := P) hR
  refine ⟨max C₁ (4*(5+5*R^2)), h₁.trans (le_max_left _ _), ?_⟩
  intro C hC N k A hN hlevel hrows hcols
  obtain ⟨hbound,hextra⟩ := max_le_iff.mp hC
  have hC₁ := h₁.trans hbound
  have hc : 0 < C := zero_lt_one.trans_le hC₁
  obtain ⟨hW,hD,hm⟩ := hcount C hbound A hlevel hrows hcols
  refine ⟨hW.trans (half_le_self (by positivity)), ?_⟩
  intro L T
  rw [receiver_bits]
  have hn : (17:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 70*C*N ≤ C*(N:ℝ)^3/4 := by
    have h : (280:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C*N)]
  have hs : 1 ≤ (N:ℝ)^3 := one_le_pow₀ (by linarith)
  have he := mul_le_mul_of_nonneg_right hextra (by positivity : 0 ≤ (N:ℝ)^3)
  linarith [((pilot_spaces_linear T (by omega) hC₁).1).trans hp]

variable {S : History → Tangent} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅}

/-- The same span works for all registers, parameters, masks and
readout times on the installation. No chronological decoder is used
to select that span. -/
theorem station_spaces (D : Reader w S A T)
    (write : ∀ β : P.box, Writer w S P A E β L C)
    (hIdle : ∀ β, finrank ℂ (write β).flagIncoming.idle.E = 1)
    (hReader : finrank ℂ D.flagIncoming.idle.E = 1)
    (hN : 9 ≤ N) (hC : 1 ≤ C)
    (hW : log2 (stationWriterCard k C) ≤ C*(N:ℝ)^3)
    (hR : log2 (stationReceiverCard A T) + log2 (Fintype.card k.Data) ≤ C*(N:ℝ)^3) :
    (∀ β, writingSpace (write β) (C*(N:ℝ)^3)) ∧
    pilotSpace T (C*(N:ℝ)^3) ∧
    (∃ n : ℕ, log2 n + log2 (Fintype.card k.Data) ≤ C*(N:ℝ)^3 ∧ 0 < n ∧
      ∃ V : Iso (Dits n) D.output, ∀ β M, T.disk ∈ M →
        ∀ t ∈ Icc (L*T.finish) (L*P.time), receivedAt D (write β) M t (projector V) = 1) ∧
    (∀ M Q (R : ReadDecoder D E M Q), T.disk ∈ M →
      let collect := fun β => received D (write β) M
      let aligned := fun β => collect β ∘ oneKraus (D.record.right.pull (unitaryOp R.undo))
      let finish := fun β => collect β ∘ R.run A.layout
      let bits := C*(N:ℝ)^3
      reachedSpace (P := P) (k := k) aligned bits ∧
      reachedSpace (P := P) (k := k) (fun β => aligned β ∘ isometry R.checked.read) bits ∧
      reachedSpace (P := P) (k := k) finish bits ∧
      reachedSpace (P := P) (k := k) (fun β => finish β ∘ R.checked.split.right.pull) bits) ∧
    ∀ β, instrumentCost D (write β) := by
  have hWrite (β : P.box) := stationWritingSpace (write β) (hIdle β) hW
  obtain ⟨hr,hp⟩ := pilot_spaces T hN hC
  obtain ⟨n,hbits,hn,V,hV⟩ := stationReceiverSpace (E := E) D hReader
    (bits := C*(N:ℝ)^3 - log2 (Fintype.card k.Data)) (le_sub_iff_add_le.mpr hR)
  have hs := le_sub_iff_add_le.mp hbits
  have hb : log2 n ≤ C*(N:ℝ)^3 := by
    rw [stationData_bits] at hs
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs
  refine ⟨hWrite,hp,⟨n,hs,hn,V,fun β M hd t ht => hV β M hd t ht (write β)⟩,?_,?_⟩
  · intro M Q R hd
    apply stationDecoderWorkspace D write M Q R hn V _ hs
    intro β
    rw [← receivedAt_final]
    exact hV β M hd _ (stationReader_terminal_mem D) (write β)
  · intro β
    exact stationInstrumentCost D (write β) (hWrite β)
      ⟨n,hb,hn,V,fun M hd t ht => hV β M hd t ht (write β)⟩ hr

end QG.Scalar.Measurements.Stations
