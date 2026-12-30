import QG.Scalar.Measurements.Stations.Pulses.StationPrefixPerturb
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionBound
import QG.Scalar.Geometry.Flow.Composition

/-! Compare the literal returned columns with the equatorial samples. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (groupAt Record)
open private boundedReal_sub from QG.Scalar.Geometry.Flow.Composition
open private normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem stationReturnedAxis_change (U V : Tangent) {b L ε K : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K)
    (hInv : ∀ f, Amplitude f → normAmp (V.inverse f) ≤ K * normAmp f)
    {a u : Amp} (ha : Amplitude a) (hu : Amplitude u)
    (he : StationSources.axisError b L ε a (dilate L (U.direct u))) :
    normAmp (V.inverse (dilate L⁻¹ a) - V.inverse (U.direct u)) ≤ K*ε := by
  obtain ⟨_, hU⟩ := U.continuous.1
  have hdu := (hU u hu).1
  have hL' := inv_pos.mpr hL
  have hUndo : dilate L⁻¹ (dilate L (U.direct u)) = U.direct u := by
    simpa only [inv_inv] using dilate_inverse hL' (U.direct u)
  have hSub : dilate L⁻¹ (a - dilate L (U.direct u)) = dilate L⁻¹ a - U.direct u := by
    calc
      _ = dilate L⁻¹ a - dilate L⁻¹ (dilate L (U.direct u)) := by
        funext k i
        simp only [dilate, Pi.sub_apply, mul_sub]
      _ = _ := by rw [hUndo]
  have hTransport : V.inverse (dilate L⁻¹ (a - dilate L (U.direct u))) =ᵐ[volume]
      V.inverse (dilate L⁻¹ a) - V.inverse (U.direct u) := by
    rw [hSub]
    exact boundedReal_sub V.continuous.2 (dilate_valid hL' ha) hdu
  rw [← normAmp_ae_eq hTransport]
  calc
    _ ≤ K * normAmp (dilate L⁻¹ (a - dilate L (U.direct u))) :=
      hInv _ (dilate_valid hL' he.1)
    _ = K * normAmp (a - dilate L (U.direct u)) := by
      simp only [normAmp, dilate_pair hL']
    _ ≤ K * ε := mul_le_mul_of_nonneg_left he.2.1 hK

theorem stationReturnedAxis_error (U : Tangent) {b L ε B : ℝ}
    (hL : 0 < L) (hB : 0 ≤ B)
    (hInv : ∀ f, Amplitude f → normAmp (U.inverse f) ≤ B * normAmp f)
    {a u : Amp} (ha : Amplitude a) (hu : Amplitude u)
    (he : StationSources.axisError b L ε a (dilate L (U.direct u))) :
    normAmp (U.inverse (dilate L⁻¹ a) - u) ≤ B * ε := by
  have he' := stationReturnedAxis_change U U hL hB hInv ha hu he
  exact (normAmp_ae_eq (Filter.EventuallyEq.rfl.sub (U.onto u hu).2)).symm.trans_le he'

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box} {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

def stationEquatorialWriterAxes (A : Slots P k) (θ : P.box) (i : Fin k.s)
    (j : AxisIndex ↥(groupAt k i none)) : Amp :=
  (P.right θ.val θ.property).f (A.sample θ j.1.val j.2)

def stationEquatorialReaderAxis (A : Slots P k) (θ : P.box)
    (j : AxisIndex A.layout.Ports) : Amp :=
  (P.right θ.val θ.property).f (A.rowSample θ j.1 j.2)

def stationEquatorialReaderAxes (A : Slots P k) (θ : P.box)
    (i : StationRows.Group k A.layout.rows)
    (j : AxisIndex ↥(A.layout.group i)) : Amp :=
  stationEquatorialReaderAxis A θ (j.1.val, j.2)

private theorem equatorialWriter_valid (i : Fin k.s) (j : AxisIndex ↥(groupAt k i none)) :
    Amplitude (stationEquatorialWriterAxes A θ i j) :=
  ((P.right θ.val θ.property).norm _ (A.shape θ j.1.val j.2).1.1).1

private theorem equatorialReader_valid (i : Row) (j : AxisIndex ↥(A.layout.group i)) :
    Amplitude (stationEquatorialReaderAxes A θ i j) :=
  ((P.right θ.val θ.property).norm _ (A.rowShape θ j.1.val j.2).1.1).1

theorem stationPredictionWriterAxis_error (W : Writer w S P A E θ L C) (hL : 0 < L)
    {B : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z θ.val,2*W.σ)]).inverse f) ≤ B * normAmp f)
    (i : Fin k.s) (j : AxisIndex ↥(groupAt k i none)) :
    normAmp (stationPredictionWriterAxes W i j - stationEquatorialWriterAxes A θ i j) ≤
      B * W.approximationError := by
  have he := (W.installed.2.1 (j.1.val,j.2)).2.2.2
  rw [W.central j.1.val j.2] at he
  have ha : Amplitude (axis W.T (j.1.val,j.2)) := stationAxis_valid W.T.skew _
  unfold stationPredictionWriterAxes returnedGroup
  rw [add_zero]
  exact stationReturnedAxis_error _ hL hB hInv ha (equatorialWriter_valid i j) he

theorem stationPredictionReaderAxis_error (D : Reader w S A T) (hL : 0 < L)
    {B : ℝ} (hB : 0 ≤ B) (r : Record) (hr : r ∈ T.records) (i : Row)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z (T.estimate r).val,D.date r i)]).inverse f) ≤ B * normAmp f)
    (j : AxisIndex ↥(A.layout.group i)) :
    normAmp (stationPredictionReaderAxes D r i j - stationEquatorialReaderAxes A (T.estimate r) i j) ≤
      B * D.approximationError := by
  have he := ((D.setup r hr i).2.2.1.2.1 j).2.2.2
  have ha : Amplitude (axis (D.frame r i) (j.1.val,j.2)) := stationAxis_valid (D.frame r i).skew _
  unfold stationPredictionReaderAxes returnedGroup
  rw [add_zero]
  exact stationReturnedAxis_error _ hL hB hInv ha (equatorialReader_valid i j) he

theorem stationPredictionWriterSynthesis_of_ideal (W : Writer w S P A E θ L C) (hL : 0 < L)
    {B R ε : ℝ} (hB : 0 ≤ B)
    (hInv : ∀ f, Amplitude f →
      normAmp ((S [(P.z θ.val,2*W.σ)]).inverse f) ≤ B * normAmp f)
    (hε : B * W.approximationError ≤ ε)
    (hIdeal : StationPrefixSynthesisBound (stationEquatorialWriterAxes A θ) Finset.univ R) :
    StationPrefixSynthesisBound (stationPredictionWriterAxes W) Finset.univ
      (stationPrefixPerturbedNorm (fun i => groupAt k i none) Finset.univ R ε) := by
  have hε' := (mul_nonneg hB W.installed.1.le).trans hε
  refine hIdeal.perturb (fun i => ?_) equatorialWriter_valid hε' (fun i _ j => ?_)
  · exact stationAxis_valid (stationReturnedGroup_shift S (P.z θ.val) hL (2*W.σ) W.T (groupAt k i none))
  · exact (stationPredictionWriterAxis_error W hL hB hInv i j).trans hε

theorem stationPredictionReaderSynthesis_of_ideal (D : Reader w S A T) (hL : 0 < L)
    {B R ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (r : Record) (hr : r ∈ T.records)
    (hInv : ∀ i : Row, ∀ f, Amplitude f →
      normAmp ((S [(P.z (T.estimate r).val,D.date r i)]).inverse f) ≤ B * normAmp f)
    (hError : B * D.approximationError ≤ ε)
    (hIdeal : StationPrefixSynthesisBound (stationEquatorialReaderAxes A (T.estimate r)) Finset.univ R) :
    StationPrefixSynthesisBound (stationPredictionReaderAxes D r) Finset.univ
      (stationPrefixPerturbedNorm A.layout.group Finset.univ R ε) := by
  refine hIdeal.perturb (fun i => ?_) equatorialReader_valid hε (fun i _ j => ?_)
  · exact stationAxis_valid (stationReturnedGroup_shift S (P.z (T.estimate r).val) hL
      (D.date r i) (D.frame r i) (A.layout.group i))
  · exact (stationPredictionReaderAxis_error D hL hB r hr i (hInv i) j).trans hError

end QG.Scalar.Measurements.Stations
