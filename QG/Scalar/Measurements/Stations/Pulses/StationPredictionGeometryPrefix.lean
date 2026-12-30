import QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry
import QG.Scalar.Measurements.Stations.Readout.StationReaderGap

/-! The synthesis and covariance inputs to the installed reader calibration. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt Record)
open private stationReaderGroup_disjoint from QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderFold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

private theorem equatorialReader_skew_zero {θ : P.box}
    (hShift : Shift (fun p => stationEquatorialReaderAxis A θ (p,false))
      (fun p => stationEquatorialReaderAxis A θ (p,true)))
    {i q : Row} (hne : i ≠ q) (p : AxisIndex ↥(A.layout.group i))
    (j : AxisIndex ↥(A.layout.group q)) :
    (pairAmp (stationEquatorialReaderAxes A θ i p) (stationEquatorialReaderAxes A θ q j)).im = 0 := by
  have hport : p.1.val ≠ j.1.val := by
    intro he
    exact Finset.disjoint_left.mp (stationReaderGroup_disjoint (A := A) hne) p.1.property
      (he ▸ j.1.property)
  have he := congrFun (congrFun (stationSkew_canonical hShift) (p.1.val,p.2)) (j.1.val,j.2)
  change 2 * (pairAmp (stationEquatorialReaderAxes A θ i p)
    (stationEquatorialReaderAxes A θ q j)).im = _ at he
  rw [show symplecticMatrix A.layout.Ports (p.1.val,p.2) (j.1.val,j.2) = 0 by
    simp [symplecticMatrix, hport]] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem stationPredictionReaderSkew_of_ideal (D : Reader w S A T) (hL : 0 < L)
    {B R ε : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hε : 0 ≤ ε) (r : Record) (hr : r ∈ T.records)
    (hInv : ∀ i : Row, ∀ f, Amplitude f →
      normAmp ((S [(P.z (T.estimate r).val,D.date r i)]).inverse f) ≤ B * normAmp f)
    (hError : B * D.approximationError ≤ ε)
    (hIdeal : StationPrefixSynthesisBound (stationEquatorialReaderAxes A (T.estimate r)) Finset.univ R)
    (hShift : Shift (fun p => stationEquatorialReaderAxis A (T.estimate r) (p,false))
      (fun p => stationEquatorialReaderAxis A (T.estimate r) (p,true)))
    {i q : Row} (hne : i ≠ q) (p : AxisIndex ↥(A.layout.group i))
    (j : AxisIndex ↥(A.layout.group q)) :
    |stationSkew (stationPredictionReaderAxes D r i) (stationPredictionReaderAxes D r q) p j| ≤
      stationPrefixPerturbedSkew R ε := by
  have hActual (i : Row) := stationAxis_valid (stationReturnedGroup_shift S (P.z (T.estimate r).val) hL
    (D.date r i) (D.frame r i) (A.layout.group i))
  have hIdealAxis (i : Row) (p : AxisIndex ↥(A.layout.group i)) :=
    (hIdeal.group (Finset.mem_univ i)).axis p
  have hAxisError (i : Row) (p : AxisIndex ↥(A.layout.group i)) :=
    (stationPredictionReaderAxis_error D hL hB r hr i (hInv i) p).trans hError
  exact stationSkew_le_of_column_errors (hActual i p) (hActual q j)
    (stationAxis_valid hShift (p.1.val,p.2)) (stationAxis_valid hShift (j.1.val,j.2))
    hR hε (hIdealAxis i p) (hIdealAxis q j) (hAxisError i p) (hAxisError q j)
    (equatorialReader_skew_zero hShift hne p j)

/-- A common reader group bound and a covariance constant for every nodup
prefix on the fitted member. The smallness test is at the total axis count. -/
theorem stationPredictionReaderBounds_of_ideal (D : Reader w S A T)
    (W : ∀ θ, Writer w S P A E θ L C) (hL : 0 < L) (r : Record) (hr : r ∈ T.records)
    {B Rw Rr εw εr : ℝ} (hB : 0 ≤ B) (hRw : 0 ≤ Rw) (hRr : 0 ≤ Rr)
    (hεw : 0 ≤ εw) (hεr : 0 ≤ εr)
    (hInvW : ∀ f, Amplitude f →
      normAmp ((S [(P.z (T.estimate r).val,2*(W (T.estimate r)).σ)]).inverse f) ≤ B * normAmp f)
    (hInvR : ∀ i : Row, ∀ f, Amplitude f →
      normAmp ((S [(P.z (T.estimate r).val,D.date r i)]).inverse f) ≤ B * normAmp f)
    (hErrorW : B * (W (T.estimate r)).approximationError ≤ εw)
    (hErrorR : B * D.approximationError ≤ εr)
    (hIdealW : StationPrefixSynthesisBound (stationEquatorialWriterAxes A (T.estimate r)) Finset.univ Rw)
    (hIdealR : StationPrefixSynthesisBound (stationEquatorialReaderAxes A (T.estimate r)) Finset.univ Rr)
    (hShift : Shift (fun p => stationEquatorialReaderAxis A (T.estimate r) (p,false))
      (fun p => stationEquatorialReaderAxis A (T.estimate r) (p,true)))
    (hSmall : stationPrefixPerturbedSkew Rr εr *
      stationPrefixAxisCount A.layout.group Finset.univ ≤ 1/2) :
    let Rw' := stationPrefixPerturbedNorm (fun i => groupAt k i none) Finset.univ Rw εw
    let Rr' := stationPrefixPerturbedNorm A.layout.group Finset.univ Rr εr
    (∀ i, stationSynthesisBound (stationPredictionReaderAxes D r i) Rr') ∧
    ∀ l : List Row, l.Nodup → ∀ f h, Amplitude f → Amplitude h →
      |stationPredictionReaderCovariance D (W (T.estimate r)) r l f h| ≤
        stationPrefixBoundConstant Rr' (stationPrefixBoundConstant Rw' 2 (2*(k.level : ℝ)+1)) 1 *
          normAmp f * normAmp h := by
  intro Rw' Rr'
  have hw := stationPredictionWriterSynthesis_of_ideal (W (T.estimate r)) hL hB hInvW hErrorW hIdealW
  have hs := stationPredictionReaderSynthesis_of_ideal D hL hB hεr r hr hInvR hErrorR hIdealR
  refine ⟨fun i => hs.group (Finset.mem_univ i), ?_⟩
  intro l hl f h hf hh
  have hw' : 0 ≤ Rw' := by dsimp [Rw', stationPrefixPerturbedNorm]; positivity
  have hs' : 0 ≤ Rr' := by dsimp [Rr', stationPrefixPerturbedNorm]; positivity
  have hδ : 0 ≤ stationPrefixPerturbedSkew Rr εr := by unfold stationPrefixPerturbedSkew; positivity
  have hsub : l.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hCount := stationPrefixAxisCount_mono (I := A.layout.group) hsub
  apply stationPredictionReaderCovariance_bound D (W (T.estimate r)) hL r l hl
    hw' hs' hδ hw (hs.mono hsub) _ _ hf hh
  · intro i _ q _ hne p j
    exact stationPredictionReaderSkew_of_ideal D hL hB hRr hεr r hr hInvR hErrorR hIdealR hShift hne p j
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hCount) hδ).trans hSmall

end QG.Scalar.Measurements.Stations
