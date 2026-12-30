import QG.Scalar.Measurements.Stations.Recovery.StationReceiverSpace
import QG.Scalar.Measurements.Stations.Writing.StationWritingSpace

/-! The terminal space costs follow from the actual prefix support clauses. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Witness QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (SpaceBudget)
open private readerRecords_nonempty from QG.Scalar.Measurements.Stations.Recovery.StationReceiverSpace

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}
  {T : PilotPlan w P N L C} {θ : P.box}

theorem stationReader_terminal_mem (D : Reader w S A T) :
    L*P.time ∈ Icc (L*T.finish) (L*P.time) := by
  obtain ⟨r, hr⟩ := readerRecords_nonempty T
  exact ⟨(D.evolve ∅ r hr).1, le_rfl⟩

theorem stationWrittenSpace (W : Writer w S P A E θ L C) {bits : ℝ}
    (hW : writingSpace W bits) :
    SpaceBudget W.ports bits ∧ SpaceBudget (W.written ∘ W.lab.split.right.pull) bits := by
  obtain ⟨n, hbits, hn, V, hPorts, _, hRead⟩ := hW
  refine ⟨⟨n, hbits, hn, V, hPorts⟩, ⟨n, hbits, hn, V, ?_⟩⟩
  have h := hRead (3*W.σ) ⟨le_rfl, W.length.2.2.2.le⟩
  change W.written (pullOp (W.lab.free (L*(3*W.σ - 3*W.σ)))
    (W.lab.split.right.pull (projector V))) = 1 at h
  have hfree : W.lab.free 0 = LinearIsometryEquiv.refl ℂ W.lab.H.E :=
    LinearIsometryEquiv.ext (QG.Scalar.Integration.apparatus_free_zero W.lab)
  have hPull (B : Op W.lab.H) : pullOp (W.lab.free 0) B = B := by
    rw [hfree]
    change (1 : Op W.lab.H) * B * 1 = B
    rw [one_mul, mul_one]
  rw [sub_self, mul_zero, hPull] at h
  exact h

theorem stationInstrumentCost (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (hW : writingSpace W (C*(N:ℝ)^3))
    (hR : ∃ n : ℕ, log2 n ≤ C*(N:ℝ)^3 ∧ 0 < n ∧ ∃ V : Iso (Dits n) D.output,
      ∀ M, T.disk ∈ M → ∀ t ∈ Icc (L*T.finish) (L*P.time), receivedAt D W M t (projector V) = 1)
    (hRecords : log2 T.records.card ≤ C*(N:ℝ)^3) : instrumentCost D W := by
  obtain ⟨hPorts, hWritten⟩ := stationWrittenSpace W hW
  obtain ⟨n, hbits, hn, V, hRead⟩ := hR
  refine ⟨hPorts, hWritten, hRecords, fun M hM => ⟨n, hbits, hn, V, ?_⟩⟩
  rw [← receivedAt_final]
  exact hRead M hM _ (stationReader_terminal_mem D)

theorem stationInstallation_instrumentCost (U : Installation w S P k E L C)
    (hRecords : ∀ d, log2 (U.pilot d).records.card ≤ C*(N:ℝ)^3)
    (θ : P.box) (d : Fin 5) : instrumentCost (U.get d) (U.write θ) := by
  obtain ⟨n, hbits, hn, V, hRead⟩ := U.receiverSpace d
  exact stationInstrumentCost (U.get d) (U.write θ) (U.writerSpace θ)
    ⟨n, hbits, hn, V, hRead θ⟩ (hRecords d)

end QG.Scalar.Measurements.Stations
