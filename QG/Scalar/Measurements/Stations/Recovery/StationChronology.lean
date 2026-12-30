import QG.Scalar.Measurements.Stations.Pulses.StationPredictionPath
import QG.Scalar.Measurements.Stations.Recovery.StationRetained

/-! The actual station collection, retaining the terminal field, the old
writer equipment and the entire recorded reader output. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.Recognition QG.Witness QG.Scalar.Records

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}
  (D : Reader w S A T) (W : Writer w S P A E θ L C)

private theorem stationFree_field (lab : Apparatus x) (t : ℝ) (B : Op x.H) :
    pullOp (lab.free t) (lab.split.left.pull B) = lab.split.left.pull (waitMap x t B) := by
  apply onTotal (pairTotal lab.split)
  rintro ⟨v,a⟩
  change (lab.free t).symm (lab.split.left.pull B (lab.free t (lab.split.pair v a))) =
    lab.split.left.pull (waitMap x t B) (lab.split.pair v a)
  apply (lab.free t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, lab.action, lab.split.first, lab.split.first, lab.action]
  change lab.split.pair (B (x.wait t v)) _ =
    lab.split.pair (x.wait t ((x.wait t).symm (B (x.wait t v)))) _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem stationReadAt_field (B : Op x.H) :
    W.readAt T.ready (W.lab.split.left.pull B) = atPilot T W B := by
  change W.written (pullOp (W.lab.free _) (W.lab.split.left.pull B)) =
    W.written (W.lab.split.left.pull (waitMap x _ B))
  rw [stationFree_field]

theorem stationReadAt_channel (t : ℝ) :
    ∃ C : Channel k.Message W.lab.H, ∀ B, C.pull B = W.readAt t B := by
  obtain ⟨start, hStart⟩ := W.initial.1
  refine ⟨postChannel (postChannel start (Witness.rotation (W.U (3*L*W.σ))))
    (Witness.rotation (W.lab.free (L*(t-3*W.σ)))), fun B => ?_⟩
  rw [postChannel_pull, postChannel_pull, rotationPull, rotationPull, ← hStart]
  rfl

private theorem stationChronology_blockRead (B : Op D.output) (r : ↥T.records) :
    readerBlockRead D.record B r = D.blockRead B r := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [readerBlockSpec, D.blockSpec]

private theorem stationChronology_memory (M : Mask) (B : Op D.output) :
    chronBlocks D W M B 1 1 = received D W M B := by
  simp only [chronBlocks, D.lab.split.left.total, one_mul, W.lab.split.right.total, mul_one]
  rw [stationReadAt_field, received, Function.comp_apply, D.read]

/-- One normal channel for each mask. It starts at the actual writer read
at pilot readiness and retains the field and old equipment beside the
reader's recorded output. -/
theorem stationChronology_exists (M : Mask) : Nonempty (Chronology D W M) := by
  let K := stationPredictionPath D W
  obtain ⟨environment, ⟨remainder⟩⟩ := hasSplit x.H W.lab.equipment
  obtain ⟨output, ⟨raw⟩⟩ := hasSplit D.output environment
  obtain ⟨before, hBefore⟩ := station_regroup (swapLegs D.lab.split) K.reader remainder
  have hRotation (U : Unitary D.lab.H D.lab.H) := stationRetained_rotation K.reader U
  choose evolve hEvolve using hRotation
  have hRecord (r : ↥T.records) := stationRetained_record D.record before raw r
  choose record hRecord using hRecord
  let initial := stationStockInsert K.incoming K.stock K.stockNorm
  let branch (r : ↥T.records) : Channel W.lab.H output :=
    postChannel (inclusionChannel initial)
      (postChannel (evolve (D.U M r.val (L*P.time))) (record r))
  have hBranch (r : ↥T.records) (B : Op D.output) (Y : Op x.H) (O : Op W.lab.equipment) :
      (branch r).pull (raw.left.pull B * raw.right.pull (remainder.left.pull Y * remainder.right.pull O)) =
        W.lab.split.left.pull (D.init (pullOp (D.U M r.val (L*P.time))
          (D.lab.split.left.pull Y * D.lab.split.right.pull (D.blockRead B r)))) *
          W.lab.split.right.pull O := by
    simp only [branch, postChannel_pull]
    rw [hRecord, stationChronology_blockRead, hBefore]
    change (inclusionChannel initial).pull ((evolve _).pull
      (K.reader.left.pull (D.lab.split.right.pull (D.blockRead B r) * D.lab.split.left.pull Y) *
        K.reader.right.pull O)) = _
    rw [← (split_commute D.lab.split Y (D.blockRead B r)).eq, hEvolve, station_inclusion_pull]
    rw [stationStockInsert_regroup W.lab.split D.lab.split K.incoming K.reader K.regroup,
      ← stationFresh_stock_pull D.lab.split D.stock D.init D.supply K.stock K.stockNorm K.stockRead]
  have hPilot : (∑ r : ↥T.records, (T.outcome r.val).adjoint * T.outcome r.val) = 1 :=
    (Finset.sum_coe_sort T.records (fun r => (T.outcome r).adjoint * T.outcome r)).trans (pilot_total T)
  let pilot (r : ↥T.records) := W.lab.split.left.pull (T.outcome r.val)
  let collect := collectBranchChannel pilot branch (stationLeftKraus_complete W.lab.split _ hPilot)
  obtain ⟨writer, hWriter⟩ := stationReadAt_channel W T.ready
  let total := postChannel writer collect
  have hActual (B : Op D.output) (Y : Op x.H) (O : Op W.lab.equipment) :
      total.pull (raw.left.pull B * raw.right.pull (remainder.left.pull Y * remainder.right.pull O)) =
        chronBlocks D W M B Y O := by
    simp only [total, postChannel_pull, collect, collectBranchChannel_pull, hWriter, chronBlocks]
    congr 1
    simp_rw [hBranch, pilot, stationOneKraus_split]
    rw [← Finset.sum_mul, ← map_sum]
  refine ⟨⟨environment, output, remainder, raw, total.pull,
    ⟨⟨total, fun _ => rfl⟩, hActual⟩, fun B => ?_⟩⟩
  have hm := hActual B 1 1
  rw [remainder.left.total, remainder.right.total, mul_one, raw.right.total, mul_one] at hm
  exact hm.trans (stationChronology_memory D W M B)

end QG.Scalar.Measurements.Stations
