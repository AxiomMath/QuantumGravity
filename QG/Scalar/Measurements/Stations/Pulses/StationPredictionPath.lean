import QG.Scalar.Measurements.Stations.Writing.StationPowerSupply
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic
import QG.Canonical.Stations
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame

/-! Chronological predicted sharp flips with the full writer register retained. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.ScalarModel.Null QG.Canonical.Stations QG.Witness
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Records (reassociateSplit_exists swapLegs)
open private station_split_left_mul from QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct
open private markPull_commute from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkFrame

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {T : PilotPlan w P N L C} {E : Code k C₅} {θ : P.box}
  (D : Reader w S A T) (W : Writer w S P A E θ L C)

local notation "Row" => StationRows.Group k A.layout.rows

/-- The very same pair of splits and stock column works for every mask,
record, tested group and logical message. -/
theorem stationPredictionPath_exists :
    ∃ K : PredictedBatteryPath D W,
      ∀ (i : Row) (u : W.lab.H.E),
        K.reader.left.pull (FlagStock.levelOp (D.battery i) (D.battery i).incoming.vector)
          (K.incoming.pair u K.stock) = K.incoming.pair u K.stock := by
  obtain ⟨Y, ⟨J⟩⟩ := hasSplit W.lab.H D.lab.equipment
  obtain ⟨R, hR, _, _, hs⟩ := reassociateSplit_exists (swapLegs W.lab.split) J D.lab.split
  obtain ⟨z, hz, hread⟩ := D.flagStockStart
  let stock := D.flagIncoming.column 0 z
  have hu : ‖stock‖ = 1 := stationIncoming_norm (A := A.layout) D.flagIncoming z hz
  let K : PredictedBatteryPath D W := {
    joint := Y
    incoming := J
    reader := swapLegs R
    regroup := fun v u a => (hR u v a).symm
    stock := stock
    stockNorm := hu
    stockRead := hread }
  refine ⟨K, fun i u => ?_⟩
  let B := (D.battery i).split.left.pull (StationFlags.pointer (D.battery i).incoming.vector)
  let bank := D.flagStock ∅ 0
  have hfix := bank.occupied (fun _ => true) (fun _ _ => rfl) 0 z i
  rw [bank.incoming] at hfix
  change B stock = stock at hfix
  change R.right.pull (D.lab.split.right.pull B) (J.pair u stock) = J.pair u stock
  rw [hs, J.second, hfix]

def stationPredictionPath : PredictedBatteryPath D W := (stationPredictionPath_exists D W).choose

theorem stationDate_injective (r : Record) (hr : r ∈ T.records) :
    Function.Injective (D.date r) := by
  intro i j h
  by_contra hne
  have hsep := (D.place.2.2.2.2 r hr).2.2 hne
  dsimp only at hsep
  rw [h, sub_self, abs_zero] at hsep
  linarith [D.pulseLaw.1]

private theorem stationOrder {I : Type} (s : Finset I) (f : I → ℝ) (hf : Function.Injective f) :
    ∃ l : List I, l.Pairwise (fun i j => f i < f j) ∧ ∀ j, j ∈ l ↔ j ∈ s := by
  let _ := LinearOrder.lift' f hf
  exact ⟨s.sort (· ≤ ·), s.sortedLT_sort.pairwise, fun _ => s.mem_sort _⟩

private def stationEnabledBefore (M : Mask) (r : Record) (i : Row) : Finset Row :=
  Finset.univ.filter fun j =>
    rowEnabled T D.date D.allow M r j ∧ D.date r j < D.date r i

/-- Take the exact enabled sublist, including the strict date comparison
and the veto. No fitting-success test enters the order. -/
def stationEarlier (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) : List Row :=
  (stationOrder (stationEnabledBefore D M r i) (D.date r) (stationDate_injective D r hr)).choose

theorem stationEarlier_pairwise (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    (stationEarlier D M r hr i).Pairwise (fun j l => D.date r j < D.date r l) :=
  (stationOrder (stationEnabledBefore D M r i) (D.date r) (stationDate_injective D r hr)).choose_spec.1

theorem stationEarlier_mem (M : Mask) (r : Record) (hr : r ∈ T.records) (i j : Row) :
    j ∈ stationEarlier D M r hr i ↔
      rowEnabled T D.date D.allow M r j ∧ D.date r j < D.date r i := by
  apply Iff.trans ((stationOrder (stationEnabledBefore D M r i) (D.date r)
    (stationDate_injective D r hr)).choose_spec.2 j)
  simp only [stationEnabledBefore, Finset.mem_filter, Finset.mem_univ, true_and]

variable (M : Mask) (r : Record) (hr : r ∈ T.records)

local notation "K" => stationPredictionPath D W

include hr in
private theorem stationReturned_commutes (i j : Row) (hji : j ≠ i) :
    Commute ((K).reader.left.pull (pullOp (D.returned r j).identify (D.retune M r j).sharpMap))
      ((K).reader.left.pull (FlagStock.levelOp (D.battery i) (D.battery i).incoming.vector)) := by
  have hop : (D.retune M r j).sharpMap ∈
      [unitaryOp (D.sharp r j), D.V r j, unitaryOp (D.retune M r j).tune,
        (D.retune M r j).sharpMap, D.programV M r j] := by
    simp
  have hc := ((D.flagPreserved M r hr j _ hop).2 i hji.symm).1
  have h := markPull_commute (D.returned r j).identify hc
  rw [FlagStock.levelOp, (D.returned r j).equipment] at h
  show _ * _ = _ * _
  rw [← station_split_left_mul, ← station_split_left_mul]
  exact congrArg (K).reader.left.pull h.eq

/-- None of the preceding installed flips consumes the incoming level of
the tested group. The input may have arbitrary correlations
with the writer register. -/
theorem stationPrediction_incoming (i : Row) (v : k.Message.E) :
    let u := (K).column D W M r (stationEarlier D M r hr i) v
    (K).reader.left.pull (FlagStock.levelOp (D.battery i) (D.battery i).incoming.vector) u = u := by
  let test := (K).reader.left.pull (FlagStock.levelOp (D.battery i) (D.battery i).incoming.vector)
  let step (u : (K).joint.E) (j : Row) :=
    (K).reader.left.pull (pullOp (D.returned r j).identify (D.retune M r j).sharpMap) u
  have aux (l : List Row) (hl : ∀ j ∈ l, j ≠ i) (u : (K).joint.E) (hu : test u = u) :
      test (l.foldl step u) = l.foldl step u := by
    induction l generalizing u with
    | nil => exact hu
    | cons j l ih =>
      refine ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (step u j) ?_
      have hji := hl j (List.mem_cons_self ..)
      have h := DFunLike.congr_fun (stationReturned_commutes D W M r hr i j hji).eq u
      change step (test u) j = test (step u j) at h
      rwa [hu, eq_comm] at h
  refine aux (stationEarlier D M r hr i) ?_ _ ((stationPredictionPath_exists D W).choose_spec i _)
  intro j hj hji
  have hd := ((stationEarlier_mem D M r hr i j).mp hj).2
  rw [hji] at hd
  exact (lt_irrefl _ hd)

/-- The remaining two expectations use a single lifted quadratic on the
actual preceding sharp column. The level equality is tested on that pair. -/
theorem predictedBattery_of_sharp_means (i : Row) (μ₀ μ₁ : ℝ)
    (hgap : (D.battery i).incomingEnergy - (D.retune M r i).out.energy = μ₀ - μ₁)
    (means : ∀ v : k.Message.E, ‖v‖ = 1 →
      let u := (K).column D W M r (stationEarlier D M r hr i) v
      let Q := stationCentralIdle (D.quadratic r i) (K).reader
      Q.mean u μ₀ ∧ Q.mean ((K).reader.left.pull
        (pullOp (D.returned r i).identify (D.retune M r i).sharpMap) u) μ₁) :
    predictedBattery D W M r i :=
  ⟨K, stationEarlier D M r hr i, stationEarlier_pairwise D M r hr i, stationEarlier_mem D M r hr i,
    stationCentralIdle (D.quadratic r i) (K).reader, μ₀, μ₁, hgap,
    fun v hv => ⟨stationPrediction_incoming D W M r hr i v, means v hv⟩⟩

end QG.Scalar.Measurements.Stations
