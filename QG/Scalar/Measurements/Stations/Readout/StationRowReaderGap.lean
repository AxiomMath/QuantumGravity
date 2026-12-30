import QG.Scalar.Measurements.Stations.Readout.StationRowChart
import QG.Scalar.Measurements.Stations.Readout.StationRowFold
import QG.Scalar.Measurements.Stations.Readout.StationRowInitial
import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson QG.Canonical.StationFlags MeasureTheory
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {C₅ : Encoder} {L C : ℝ}
  {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

open private stationReaderGroup_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderFold

local notation "Row" => StationRows.Group k A.layout.rows

/-- The two reader traces agree individually with the chronological predicted means. -/
theorem stationRowReaderMeans (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C)
    (hL : 0 < L) (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row)
    {lab : Apparatus x}
    (Z : Central (w := w) lab (returnedGroup w S (P.z (T.estimate r).val) L
      (D.date r i) (D.frame r i) (A.layout.group i)))
    (hZ : ∀ j, Z.ambient (j,true) = Complex.I • Z.ambient (j,false))
    (U : ∀ j : Fin k.s, Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(groupAt k j none)) ℝ)
    (G : ∀ j : Row, Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(A.layout.group j)) ℝ)
    (hU : ∀ j p, let V := W (T.estimate r)
      returnedGroup w S (P.z (T.estimate r).val) L (2*V.σ) V.T (groupAt k j none) 0 p
        =ᵐ[volume] ∑ l, U j l p • Z.ambient l)
    (hG : ∀ j p, stationPredictionReaderAxes D r j p =ᵐ[volume] ∑ l, G j l p • Z.ambient l)
    (b₀ : k.Ports → Bit) :
    let α := k.Ports ⊕ (Fin Z.modes ⊕ A.layout.Ports)
    let q : α → Option Bit := Sum.elim (fun j => some (b₀ j)) (fun _ => none)
    let B := stationMomentWeight k.level q
    let X := stationStockAxes (fun j : Fin Z.modes => (Sum.inr (.inl j) : α))
    let Z₀ := fun j => stationStockAxes (fun p : ↥(groupAt k j none) => (Sum.inl p.val : α))
    let Z₁ := fun j => stationStockAxes (fun p : ↥(A.layout.group j) => (Sum.inr (.inr p.val) : α))
    let written := (List.ofFn (fun j : Fin k.s => j)).foldl
      (fun R j => R + (Z₀ j-R*U j)*symplecticAdjoint (U j)) X
    let P₀ := (stationEarlier D M r hr i).foldl
      (fun R j => R + (Z₁ j-R*G j)*symplecticAdjoint (G j)) written
    let P₁ := P₀ + (Z₁ i-P₀*G i)*symplecticAdjoint (G i)
    (P₀*Z.coefficient*P₀ᵀ*B).trace =
        stationPredictionReaderMean D (W (T.estimate r)) r i (stationEarlier D M r hr i) ∧
    (P₁*Z.coefficient*P₁ᵀ*B).trace =
        stationPredictionReaderMean D (W (T.estimate r)) r i (stationEarlier D M r hr i ++ [i]) := by
  intro α q B X Z₀ Z₁ written P₀ P₁
  let V := W (T.estimate r)
  let earlier := stationEarlier D M r hr i
  let writerRows := List.ofFn (fun j : Fin k.s => j)
  let writerAxes (j : Fin k.s) :=
    returnedGroup w S (P.z (T.estimate r).val) L (2*V.σ) V.T (groupAt k j none) 0
  let f (j : Fin Z.modes) : α := Sum.inr (.inl j)
  let writerPort (j : Fin k.s) (p : ↥(groupAt k j none)) : α := Sum.inl p.val
  let readerPort (j : Row) (p : ↥(A.layout.group j)) : α := Sum.inr (.inr p.val)
  have hWriterShift (j : Fin k.s) :
      Shift (fun p => writerAxes j (p,false)) (fun p => writerAxes j (p,true)) :=
    stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (2*V.σ) V.T (groupAt k j none)
  have hReaderShift (j : Row) :
      Shift (fun p => stationPredictionReaderAxes D r j (p,false))
        (fun p => stationPredictionReaderAxes D r j (p,true)) :=
    stationReturnedGroup_shift S (P.z (T.estimate r).val) hL (D.date r j)
      (D.frame r j) (A.layout.group j)
  have hField := stationRowInitial k.level q f (by intro a b hab; cases hab; rfl)
  have hWriter (j : Fin k.s) := stationRowInitial k.level q (writerPort j)
    (by intro a b hab; exact Subtype.ext (Sum.inl.inj hab))
  have hReader (j : Row) := stationRowInitial k.level q (readerPort j)
    (by intro a b hab; exact Subtype.ext (Sum.inr.inj (Sum.inr.inj hab)))
  have hWriterWeight (j : Fin k.s) := (hWriter j).2.1 (2*(k.level : ℝ)+1) (fun _ => rfl)
  have hReaderWeight (j : Row) := (hReader j).2.1 1 (fun _ => rfl)
  have hWriterApart (j m : Fin k.s) (hne : j ≠ m) : (Z₀ j)ᵀ * B * Z₀ m = 0 := by
    apply (hWriter j).2.2.1 (writerPort m)
    intro p p' hp
    have he := Sum.inl.inj hp
    have hj := p.property
    have hm := p'.property
    simp only [groupAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hj hm
    exact hne (hj.symm.trans ((congrArg (fun v : k.Ports => v.2.1) he).trans hm))
  have hReaderApart (j m : Row) (hne : j ≠ m) : (Z₁ j)ᵀ * B * Z₁ m = 0 := by
    apply (hReader j).2.2.1 (readerPort m)
    intro p p' hp
    exact Finset.disjoint_left.mp (stationReaderGroup_disjoint hne) p.property
      ((Sum.inr.inj (Sum.inr.inj hp)).symm ▸ p'.property)
  have hWriterNodup : writerRows.Nodup := List.pairwise_ofFn.mpr (fun _ _ h => h.ne)
  have hX := hField.2.2.2 Z.ambient Z.symplectic hZ (fun _ => rfl)
  have hWrite := stationRowFold stationVacuum_covariance Z.symplectic writerAxes
    hWriterShift U hU X Z₀ B (2*(k.level : ℝ)+1) hField.1 hX writerRows hWriterNodup
    (fun j _ => by
      convert hWriterWeight j using 2
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h])
    (fun j _ => hField.2.2.1 (writerPort j) (fun _ _ h => by simp [f, writerPort] at h))
    (fun j _ m _ => hWriterApart j m)
  have hWritten : writtenᵀ * B * written =
      stationCovMatrix (stationPredictionWriterCovariance V) Z.ambient Z.ambient := hWrite.1
  have hWrittenCross (j : Row) : writtenᵀ * B * Z₁ j = 0 :=
    hWrite.2 (Z₁ j)
      (hField.2.2.1 (readerPort j) (fun _ _ h => by
        have hInner := Sum.inr.inj h
        simp at hInner))
      (fun m _ => (hWriter m).2.2.1 (readerPort j) (fun _ _ h => by simp [writerPort, readerPort] at h))
  have hEarlier : earlier.Nodup :=
    (stationEarlier_pairwise D M r hr i).imp (fun h he => h.ne (congrArg (D.date r) he))
  have hRead := stationRowFold (stationPredictionWriter_form V hL) Z.symplectic
    (stationPredictionReaderAxes D r) hReaderShift G hG written Z₁ B 1 hField.1 hWritten
    earlier hEarlier (fun j _ => by
      convert hReaderWeight j using 2
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]) (fun j _ => hWrittenCross j)
    (fun j _ m _ => hReaderApart j m)
  have hP₀ : P₀ᵀ * B * P₀ =
      stationCovMatrix (stationPredictionReaderCovariance D V r earlier) Z.ambient Z.ambient :=
    hRead.1
  have hP₀Cross : P₀ᵀ * B * Z₁ i = 0 :=
    hRead.2 (Z₁ i) (hWrittenCross i) (fun j hj =>
      hReaderApart j i (fun he => ((stationEarlier_mem D M r hr i j).mp hj).2.ne
        (congrArg (D.date r) he)))
  have hP₁ := (stationRowCovariance (I' := A.layout.group i)
    (stationPredictionReader_form D V hL r earlier) Z.symplectic (hReaderShift i)
    (G i) (hG i) P₀ (Z₁ i) B 1 hField.1 hP₀
    (by
      convert hReaderWeight i using 2
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]) hP₀Cross).1
  have hOut : P₁ᵀ * B * P₁ =
      stationCovMatrix (stationPredictionReaderCovariance D V r (earlier ++ [i])) Z.ambient Z.ambient := by
    simpa only [stationPredictionReaderCovariance, List.foldl_append, List.foldl_cons,
      List.foldl_nil] using hP₁
  exact ⟨stationRowChart (D.quadratic r i) Z (hReaderShift i)
      (stationPredictionReader_form D V hL r earlier) P₀ B hP₀,
    stationRowChart (D.quadratic r i) Z (hReaderShift i)
      (stationPredictionReader_form D V hL r (earlier ++ [i])) P₁ B hOut⟩

/-- The stock traces give the signed drop in the reference reader means. -/
theorem stationRowReaderGap (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C)
    (hL : 0 < L) (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row)
    {lab : Apparatus x}
    (Z : Central (w := w) lab (returnedGroup w S (P.z (T.estimate r).val) L
      (D.date r i) (D.frame r i) (A.layout.group i)))
    (hZ : ∀ j, Z.ambient (j,true) = Complex.I • Z.ambient (j,false))
    (U : ∀ j : Fin k.s, Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(groupAt k j none)) ℝ)
    (G : ∀ j : Row, Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ↥(A.layout.group j)) ℝ)
    (hU : ∀ j p, let V := W (T.estimate r)
      returnedGroup w S (P.z (T.estimate r).val) L (2*V.σ) V.T (groupAt k j none) 0 p
        =ᵐ[volume] ∑ l, U j l p • Z.ambient l)
    (hG : ∀ j p, stationPredictionReaderAxes D r j p =ᵐ[volume] ∑ l, G j l p • Z.ambient l)
    (b₀ : k.Ports → Bit) :
    let α := k.Ports ⊕ (Fin Z.modes ⊕ A.layout.Ports)
    let q : α → Option Bit := Sum.elim (fun j => some (b₀ j)) (fun _ => none)
    let B := stationMomentWeight k.level q
    let X := stationStockAxes (fun j : Fin Z.modes => (Sum.inr (.inl j) : α))
    let Z₀ := fun j => stationStockAxes (fun p : ↥(groupAt k j none) => (Sum.inl p.val : α))
    let Z₁ := fun j => stationStockAxes (fun p : ↥(A.layout.group j) => (Sum.inr (.inr p.val) : α))
    let written := (List.ofFn (fun j : Fin k.s => j)).foldl
      (fun R j => R + (Z₀ j-R*U j)*symplecticAdjoint (U j)) X
    let P₀ := (stationEarlier D M r hr i).foldl
      (fun R j => R + (Z₁ j-R*G j)*symplecticAdjoint (G j)) written
    let P₁ := P₀ + (Z₁ i-P₀*G i)*symplecticAdjoint (G i)
    stationReferenceReaderGap D W M r i =
      (P₀*Z.coefficient*P₀ᵀ*B).trace - (P₁*Z.coefficient*P₁ᵀ*B).trace := by
  dsimp only
  rw [stationReferenceReaderGap_mem D W M r hr i]
  obtain ⟨hBefore, hAfter⟩ := stationRowReaderMeans D W hL M r hr i Z hZ U G hU hG b₀
  rw [hBefore, hAfter]

end QG.Scalar.Measurements.Stations
