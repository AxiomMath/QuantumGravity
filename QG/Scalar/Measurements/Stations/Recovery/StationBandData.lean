import QG.Scalar.Measurements.Stations.Recovery.StationBandSize
import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame

/-! The installed shifts and their comparison columns at moving return dates. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (groupAt Record)
open private boundedReal_amp from QG.Scalar.Geometry.Flow.Composition
open private equatorialWriter_valid equatorialReader_valid from
  QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}

theorem stationWriterGroup_near (W : Writer w S P A E θ L C) (hL : 0 < L)
    (β : P.box) {s : ℝ} (hs : s ∈ Icc (-W.σ) W.σ) {K G : ℝ}
    (hK : ∀ φ : P.box, ∀ t ∈ Icc 0 P.time, Geometry.TangentBound K (S [(P.z φ.val,t)]))
    (hG : stationBoundedAxesOn N b G (fun i j => (P.right θ.val θ.property).f (A.sample θ i j)))
    (i : Fin k.s) :
    let U := S [(P.z θ.val,2*W.σ)]
    let V := S [(P.z β.val,2*W.σ+s)]
    let f := returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s
    2*W.σ+s ∈ Icc 0 P.time ∧ Shift (fun j => f (j,false)) (fun j => f (j,true)) ∧
    ∀ j, j.1.val.2.1 = i ∧ normAmp (f j) ≤ K*W.approximationError + K*K*G ∧
      let g := V.inverse (U.direct (stationEquatorialWriterAxes A θ i j))
      Amplitude g ∧ normAmp (f j - g) ≤ K * W.approximationError := by
  dsimp only
  obtain ⟨ht, hSize⟩ := stationWriterGroup_size W hL β hs hK hG i
  have hV := hK β _ ht
  refine ⟨ht, ?_, fun j => ?_⟩
  · simpa only [returnedGroup, add_zero] using
      stationReturnedGroup_shift S (P.z β.val) hL (2*W.σ+s) W.T (groupAt k i none)
  · have hMember : j.1.val.2.1 = i := by
      simpa only [groupAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true] using j.1.property
    have hValid := boundedReal_amp (S [(P.z θ.val,2*W.σ)]).continuous.1
      (equatorialWriter_valid (A := A) (θ := θ) i j)
    exact ⟨hMember, hSize j, boundedReal_amp (S [(P.z β.val,2*W.σ+s)]).continuous.2 hValid,
      stationWriterGroup_change W hL β s (zero_le_one.trans hV.1)
        (fun f hf => (hV.2 f hf).2) i j⟩

theorem stationReaderGroup_near (D : Reader w S A T) (hL : 0 < L)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
    (β : P.box) {s : ℝ} (hs : s ∈ Icc (-D.σ) D.σ) {K G : ℝ}
    (hK : ∀ φ : P.box, ∀ t ∈ Icc 0 P.time, Geometry.TangentBound K (S [(P.z φ.val,t)]))
    (hG : stationBoundedAxesOn N b G (fun l j => stationEquatorialReaderAxis A (T.estimate r) (l,j))) :
    let U := S [(P.z (T.estimate r).val,D.date r i)]
    let V := S [(P.z β.val,D.date r i+s)]
    let f := returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s
    D.date r i+s ∈ Icc 0 P.time ∧ Shift (fun j => f (j,false)) (fun j => f (j,true)) ∧
    ∀ j, j.1.val.2.1 = i.1 ∧ normAmp (f j) ≤ K*D.approximationError + K*K*G ∧
      let g := V.inverse (U.direct (stationEquatorialReaderAxes A (T.estimate r) i j))
      Amplitude g ∧ normAmp (f j - g) ≤ K * D.approximationError := by
  dsimp only
  obtain ⟨ht, hSize⟩ := stationReaderGroup_size D hL r hr i β hs hK hG
  have hV := hK β _ ht
  refine ⟨ht, ?_, fun j => ?_⟩
  · simpa only [returnedGroup, add_zero] using
      stationReturnedGroup_shift S (P.z β.val) hL (D.date r i+s) (D.frame r i) (A.layout.group i)
  · have hMember := (StationRows.Layout.mem_group A.layout j.1.val i).mp j.1.property
    have hValid := boundedReal_amp (S [(P.z (T.estimate r).val,D.date r i)]).continuous.1
      (equatorialReader_valid (θ := T.estimate r) i j)
    exact ⟨hMember.1, hSize j, boundedReal_amp (S [(P.z β.val,D.date r i+s)]).continuous.2 hValid,
      stationReaderGroup_change D hL r hr i β s (zero_le_one.trans hV.1)
        (fun f hf => (hV.2 f hf).2) j⟩

end QG.Scalar.Measurements.Stations
