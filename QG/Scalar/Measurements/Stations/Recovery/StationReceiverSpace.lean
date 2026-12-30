import QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
import QG.Scalar.Measurements.Stations.Pulses.StationOccupationFinite
import QG.Scalar.Measurements.Stations.Readout.ReaderCollect

/-! One output space for all masks, public records and actual reader stops. -/

noncomputable section
open Set Module
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness
open QG.ScalarModel.Stations (Record)
open private isometry_mono isometry_one from QG.Scalar.Measurements.Stations.Writing.StationFlagPrefix

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}
  {T : PilotPlan w P N L C}

abbrev StationReceiverLabels (A : Slots P k) (C : ℝ) :=
  StationOccupationLabels A.layout.group (fun _ => ⌊C*k.cols⌋₊)
    (fun i => (i.1, some i.2))

def stationReceiverCard (A : Slots P k) (T : PilotPlan w P N L C) :=
  Nat.card (↥T.records × Mask × StationReceiverLabels A C)

theorem stationReceiverCard_eq (A : Slots P k) (T : PilotPlan w P N L C) :
    stationReceiverCard A T = T.records.card * (Nat.card Mask * Nat.card (StationReceiverLabels A C)) := by
  rw [stationReceiverCard, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ↥T.records),
    Fintype.card_coe]

private theorem stationChannel_mono {H K : Hilbert} (J : Channel H K) :
    Monotone J.pull := by
  intro A B h
  apply sub_nonneg.mp
  rw [← map_sub]
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  apply (ContinuousLinearMap.isPositive_iff' _).mpr
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, fun v => ?_⟩
  · rw [← pullAdjoint, hPos.isSelfAdjoint.adjoint_eq]
  · have hh := J.cp 1 (fun _ _ => B-A)
        (fun a => by simpa only [Fin.sum_univ_one] using hPos.inner_nonneg_right (a 0))
        (fun _ => v)
    simp only [Fin.sum_univ_one] at hh
    rw [← inner_conj_symm (J.pull (B-A) v) v, Complex.nonneg_iff, Complex.conj_re, Complex.conj_im]
    have hz : (⟪v, (J.pull (B-A)) v⟫_ℂ).im = 0 := hh.2.symm
    exact ⟨hh.1, by rw [hz, neg_zero]⟩

private theorem readerRecords_nonempty (T : PilotPlan w P N L C) : T.records.Nonempty := by
  by_contra h
  have ht := pilot_total T
  unfold PilotPlan.total at ht
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at ht
  have h0 := DFunLike.congr_fun ht x.o
  change (0 : x.H.E) = x.o at h0
  have hn := Cutoffs.vacuumNorm x.D
  change ‖x.o‖ = 1 at hn
  rw [← h0, norm_zero] at hn
  exact zero_ne_one hn

private theorem readerBank_start (D : Reader w S A T) (M : Mask) (r : Record) :
    D.init (D.lab.split.right.pull (stationReadingBank D M r).starProjection) = 1 := by
  obtain ⟨z, _, hz⟩ := D.flagStockStart
  let K := stationReadingBank D M r
  have hmem : D.flagIncoming.column 0 z ∈ K := by
    rw [← (D.flagStock M r).incoming_column]
    exact stationOccupation_column_mem _ (stationOccupation_zero _ _) (fun _ _ => rfl) _
  have hfix : K.starProjection (D.flagIncoming.column 0 z) = D.flagIncoming.column 0 z :=
    K.starProjection_eq_self_iff.mpr hmem
  have hs : D.stock.read K.starProjection = 1 := by
    rw [hz, show ev (D.flagIncoming.column 0 z) K.starProjection = ev (D.flagIncoming.column 0 z) 1 from by
      unfold ev
      rw [hfix, one_apply_eq_self], ← hz, readOne]
  simpa only [D.lab.split.left.total, one_mul, hs, one_smul] using (D.supply.2 (1 : Op x.H) K.starProjection)

private theorem readerBlock_eq (D : Reader w S A T) (Y : Op D.output) (r : ↥T.records) :
    D.blockRead Y r = isometry (readerRecordInsert D.record r) Y := by
  apply operatorDiag
  intro v
  exact (D.blockSpec Y r v v).trans (readerBlockSpec D.record Y r v v).symm

private theorem readerBlock_bounds (D : Reader w S A T) (M : Mask) (r : ↥T.records)
    (K : Submodule ℂ D.output.E) [K.HasOrthogonalProjection]
    [FiniteDimensional ℂ (stationReadingBank D M r.val)]
    (hK : (stationReadingBank D M r.val).map (readerRecordInsert D.record r).toLinearMap ≤ K) :
    (stationReadingBank D M r.val).starProjection ≤ D.blockRead K.starProjection r ∧
      D.blockRead K.starProjection r ≤ 1 := by
  let I := readerRecordInsert D.record r
  let B := stationReadingBank D M r.val
  let Q := B.map I.toLinearMap
  have : FiniteDimensional ℂ Q := inferInstance
  rw [readerBlock_eq]
  have hCompose : isometry I Q.starProjection = B.starProjection := by
    apply ContinuousLinearMap.ext
    intro v
    change I.toContinuousLinearMap.adjoint (Q.starProjection (I v)) = B.starProjection v
    rw [← I.map_starProjection B, adjointIso]
  have hU : K.starProjection ≤ 1 := (show IsStarProjection K.starProjection from
    ⟨K.isIdempotentElem_starProjection, isSelfAdjoint_starProjection K⟩).le_one
  exact ⟨hCompose ▸ isometry_mono I (Submodule.starProjection_le_starProjection_iff.mpr hK),
    (isometry_mono I hU).trans_eq (isometry_one I)⟩

private theorem readerSupportedBlock (D : Reader w S A T) (M : Mask) (r : ↥T.records)
    {Q : Op D.lab.equipment} (hLower : (stationReadingBank D M r.val).starProjection ≤ Q)
    (hUpper : Q ≤ 1) {t : ℝ} (ht : t ∈ Icc (L*T.finish) (L*P.time)) :
    D.init (pullOp (D.U M r.val t) (D.lab.split.right.pull Q)) = 1 := by
  obtain ⟨J, hJ⟩ := D.supply.1
  have hmono : Monotone D.init := fun _ _ h => by rw [hJ, hJ]; exact stationChannel_mono J h
  have hU : Monotone (pullOp (D.U M r.val t)) := fun _ _ h => by
    rw [← rotationPull, ← rotationPull]
    exact stationChannel_mono _ h
  have hm : Monotone (D.init ∘ pullOp (D.U M r.val t) ∘ D.lab.split.right.pull) :=
    hmono.comp (hU.comp (stationChannel_mono D.lab.split.right))
  have hl := hm hLower
  have hu := hm hUpper
  change D.init (pullOp (D.U M r.val t) (D.lab.split.right.pull
    (stationReadingBank D M r.val).starProjection)) ≤ _ at hl
  change _ ≤ D.init (pullOp (D.U M r.val t) (D.lab.split.right.pull 1)) at hu
  rw [stationReadingBank_prefix D M r.val r.property ht, readerBank_start] at hl
  rw [D.lab.split.right.total, unitPull, hJ, J.total] at hu
  exact le_antisymm hu hl

/-- The record coordinate is tagged once. The support includes every mask
and record on the same output Hilbert space for all writers and stop times. -/
theorem stationReceiverSpace (D : Reader w S A T)
    (hIdle : finrank ℂ D.flagIncoming.idle.E = 1) {bits : ℝ}
    (hBits : log2 (stationReceiverCard A T) ≤ bits) :
    ∃ n : ℕ, log2 n ≤ bits ∧ 0 < n ∧
      ∃ V : Iso (Dits n) D.output, ∀ β M, T.disk ∈ M →
        ∀ t ∈ Icc (L*T.finish) (L*P.time),
          ∀ W : Writer w S P A E β L C, receivedAt D W M t (projector V) = 1 := by
  have : Finite {n : A.layout.Ports → ℕ // StationOccupation A.layout.group (fun _ => ⌊C*k.cols⌋₊) n} :=
    stationOccupation_finite _ _ (fun i => stationReaderGroups_cover (A := A) i)
  obtain ⟨z, hzn, _⟩ := D.flagStockStart
  have hz : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact zero_ne_one hzn
  let idx := ↥T.records × Mask × StationReceiverLabels A C
  let f (p : idx) : D.output.E :=
    readerRecordInsert D.record p.1 (stationOccupationGenerator (D.flagStock p.2.1 p.1.val) z p.2.2)
  let U := Submodule.span ℂ (range f)
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (finite_range f)
  have hf : ∃ p, f p ≠ 0 := by
    obtain ⟨r, hr⟩ := readerRecords_nonempty T
    obtain ⟨i, hi⟩ := stationOccupationGenerator_nonzero (groups := A.layout.group)
      (cap := fun _ => ⌊C*k.cols⌋₊) (D.flagStock ∅ r) hz
    exact ⟨(⟨r, hr⟩, ∅, i), fun h => hi ((readerRecordInsert D.record ⟨r, hr⟩).injective
      (h.trans (map_zero _).symm))⟩
  obtain ⟨n, hn, hcard, V, hV⟩ := stationSpan_isometry f U rfl hf
  refine ⟨n, (stationSpace_log_mono hn hcard).trans hBits, hn, V, ?_⟩
  intro β M _ t ht W
  rw [hV]
  have hEach (r : ↥T.records) : D.init (pullOp (D.U M r.val t)
      (D.lab.split.right.pull (D.blockRead U.starProjection r))) = 1 := by
    have hSpan : stationReadingBank D M r.val = _ :=
      stationOccupation_span (D.flagStock M r.val) A.layout.group (fun _ => ⌊C*k.cols⌋₊) hIdle hz
    let : FiniteDimensional ℂ (stationReadingBank D M r.val) :=
      hSpan ▸ FiniteDimensional.span_of_finite ℂ (finite_range _)
    have hIncluded : (stationReadingBank D M r.val).map (readerRecordInsert D.record r).toLinearMap ≤ U := by
      rw [hSpan, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨(r, M, i), rfl⟩
    obtain ⟨hl, hu⟩ := readerBlock_bounds D M r U hIncluded
    exact readerSupportedBlock D M r hl hu ht
  have hOne : atPilot T W 1 = 1 := by
    obtain ⟨J, hJ⟩ := W.initial.1
    change W.start (pullOp (W.U (3*L*W.σ)) (W.lab.split.left.pull (pullOp (x.wait _) 1))) = 1
    rw [unitPull, W.lab.split.left.total, unitPull, hJ, J.total]
  have hc := (Finset.sum_coe_sort T.records (fun r => (T.outcome r).adjoint * T.outcome r)).trans (pilot_total T)
  have hSum : (∑ r : ↥T.records, oneKraus (T.outcome r.val)
        (D.init (pullOp (D.U M r.val t) (D.lab.split.right.pull (D.blockRead U.starProjection r))))) =
      ∑ r : ↥T.records, (T.outcome r.val).adjoint * T.outcome r.val := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hEach r]
    rfl
  exact (congrArg (atPilot T W) (hSum.trans hc)).trans hOne

end QG.Scalar.Measurements.Stations
