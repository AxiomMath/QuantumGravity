import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderStep

/-! Exact incoming and outgoing means on the tested reader's predicted
sharp path, through the actual chronological enabled list. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}
  (D : Reader w S A T) (W : Writer w S P A E θ L C)

local notation "Row" => StationRows.Group k A.layout.rows

def stationPredictionReaderCovariance (r : Record) (l : List Row) : Amp → Amp → ℝ :=
  l.foldl (fun C i => stationPrefixCovariance 1 (stationPredictionReaderAxes D r i) C)
    (stationPredictionWriterCovariance W)

private theorem stationReaderGroup_disjoint {i j : Row} (h : i ≠ j) :
    Disjoint (A.layout.group i) (A.layout.group j) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  rw [StationRows.Layout.mem_group] at hp hq
  exact h (Prod.ext (hp.1.symm.trans hq.1)
    (Prod.ext (hp.2.1.symm.trans hq.2.1) (hp.2.2.symm.trans hq.2.2)))

theorem stationPredictionReaderFold (K : PredictedBatteryPath D W)
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar) (hL : 0 < L)
    (M : Mask) (r : Record) (hr : r ∈ T.records) (l : List Row) (hl : l.Nodup)
    (v : k.Message.E) (hv : ‖v‖ = 1) :
    Nonempty (StationPrefixMoments (stationReaderPrefixOrbit K) (stationReaderPrefixEquipment K)
      (stationPrefixUnused A.layout.group l Set.univ) (K.column D W M r l v)
      (stationPredictionReaderCovariance D W r l) 1) := by
  obtain ⟨⟨mom⟩,hCut⟩ := stationPredictionReaderStock K F hF hL v hv
  let steps := stationPredictionReaderStep K F hF hL M r hr
  have hDis : l.Pairwise (fun i j => Disjoint (A.layout.group i) (A.layout.group j)) :=
    hl.imp fun h => stationReaderGroup_disjoint h
  have h := (stationPrefix_fold steps l hDis
    (fun _ _ _ _ => Set.mem_univ _) (fun i _ => hCut i) mom).1
  have hStep (a : K.joint.E) (i : Row) : (steps i).unitary a =
      K.reader.left.pull (pullOp (D.returned r i).identify (D.retune M r i).sharpMap) a := by
    change unitaryOp (stationPrefixIdleLift K.reader
      (stationPrefixReturned (D.returned r i) (stationProgrammedSharp (D.retune M r i)))) a = _
    rw [stationPrefixIdleLift_op, stationPrefixReturned_op, stationProgrammedSharp_op]
  have hRun : stationPrefixRun steps l (K.initial D W v) = K.column D W M r l v := by
    unfold stationPrefixRun PredictedBatteryPath.column
    congr 1
    funext a i
    exact hStep a i
  rw [hRun] at h
  exact h

def stationPredictionReaderMean (r : Record) (i : Row) (l : List Row) : ℝ :=
  ∑ j, ∑ p, (D.quadratic r i).coefficient j p *
    stationPredictionReaderCovariance D W r l ((D.quadratic r i).ambient j) ((D.quadratic r i).ambient p)

private theorem stationPredictionReaderIdle_mean (K : PredictedBatteryPath D W)
    (r : Record) (i : Row) (u : K.joint.E) (C : Amp → Amp → ℝ) (unused : Set A.layout.Ports)
    (M : StationPrefixMoments (stationReaderPrefixOrbit K) (stationReaderPrefixEquipment K)
      unused u C 1) :
    (stationCentralIdle (D.quadratic r i) K.reader).mean u
      (∑ j, ∑ p, (D.quadratic r i).coefficient j p * C ((D.quadratic r i).ambient j) ((D.quadratic r i).ambient p)) := by
  let Q := D.quadratic r i
  let Z := stationCentralIdle Q K.reader
  have hAmp (j : AxisIndex (Fin Q.modes)) : Amplitude (Q.ambient j) := by
    rcases j with ⟨j,_|_⟩
    · exact (Q.symplectic.1 j).1
    · exact (Q.symplectic.1 j).2
  refine ⟨fun j => M.field (Q.ambient j), fun j => ?_, ?_⟩
  · change Graph (Z.field j).operator u (M.field (Q.ambient j))
    apply ((stationWave_stone (Z.field j)).2 _ _).mp
    apply (M.derivative _ (hAmp j)).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro t
    change (Z.field j).bounded (fun a => cis (t*a)) u = stationReaderPrefixOrbit K (Q.ambient j) t u
    rw [Z.weyl, Q.weyl, stationReaderPrefixOrbit, stationPrefixOrbit_op]
  · simp only [M.covariance _ _ (hAmp _) (hAmp _)]
    rfl

/-- The two literal means required by `predictedBattery_of_sharp_means`.
The value in each mean depends only on the geometry and the preceding
list, uniformly for every unit logical vector. -/
theorem stationPredictionReaderMeans (F : Sectors x.H) (hF : x.F = F.fock c.hbar) (hL : 0 < L)
    (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) :
    ∀ v : k.Message.E, ‖v‖ = 1 →
      let K := stationPredictionPath D W
      let earlier := stationEarlier D M r hr i
      let u := K.column D W M r earlier v
      let Q := stationCentralIdle (D.quadratic r i) K.reader
      Q.mean u (stationPredictionReaderMean D W r i earlier) ∧
      Q.mean (K.reader.left.pull (pullOp (D.returned r i).identify (D.retune M r i).sharpMap) u)
        (stationPredictionReaderMean D W r i (earlier ++ [i])) := by
  intro v hv K earlier u Q
  have hPair : earlier.Pairwise (fun j l => D.date r j < D.date r l) :=
    stationEarlier_pairwise D M r hr i
  have hNodup : earlier.Nodup := hPair.imp fun h hEq => h.ne (congrArg (D.date r) hEq)
  have hAppend : (earlier ++ [i]).Nodup := by
    apply (List.pairwise_append.mpr ⟨hNodup, by simp, ?_⟩)
    intro j hj p hp
    have hp' : p = i := List.mem_singleton.mp hp
    subst p
    have hj' := ((stationEarlier_mem D M r hr i j).mp hj).2
    exact fun h => hj'.ne (congrArg (D.date r) h)
  obtain ⟨inMom⟩ := stationPredictionReaderFold D W K F hF hL M r hr earlier hNodup v hv
  obtain ⟨outMom⟩ := stationPredictionReaderFold D W K F hF hL M r hr (earlier ++ [i]) hAppend v hv
  have hOut : K.column D W M r (earlier ++ [i]) v =
      K.reader.left.pull (pullOp (D.returned r i).identify (D.retune M r i).sharpMap) u := by
    unfold PredictedBatteryPath.column
    rw [List.foldl_append]
    rfl
  have hin := stationPredictionReaderIdle_mean D W K r i _ _ _ inMom
  have hout := stationPredictionReaderIdle_mean D W K r i _ _ _ outMom
  rw [hOut] at hout
  exact ⟨hin, hout⟩

/-- The installed prediction holds when the lead's signed gap equals the
difference of the two explicitly computed means. -/
theorem stationPredictionReader_of_gap (F : Sectors x.H) (hF : x.F = F.fock c.hbar) (hL : 0 < L)
    (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row)
    (hgap : (D.battery i).incomingEnergy - (D.retune M r i).out.energy =
      stationPredictionReaderMean D W r i (stationEarlier D M r hr i) -
        stationPredictionReaderMean D W r i (stationEarlier D M r hr i ++ [i])) :
    predictedBattery D W M r i :=
  predictedBattery_of_sharp_means D W M r hr i _ _ hgap
    (stationPredictionReaderMeans D W F hF hL M r hr i)

end QG.Scalar.Measurements.Stations
