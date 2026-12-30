import QG.Scalar.Measurements.Stations.Recovery.StationBandReturn
import QG.Scalar.Measurements.Stations.Pulses.StationArrayPrefix
import QG.Scalar.Measurements.Stations.Readout.StationReaderEnergy

/-! Bounds on the returned writer and reader axes throughout their switches. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Shares ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationFlags
open ScalarModel.Stations (groupAt Record)
open private boundedReal_amp norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition
open private equatorialWriter_valid equatorialReader_valid from
  QG.Scalar.Measurements.Stations.Pulses.StationPredictionGeometry

set_option autoImplicit false

private theorem returnedAxis_size {U V : Tangent} {K G error : ℝ}
    (hU : Geometry.TangentBound K U) (hV : Geometry.TangentBound K V)
    {a u : Amp} (ha : Amplitude a) (hu : Amplitude u) (hNorm : normAmp u ≤ G)
    (he : normAmp (V.inverse a - V.inverse (U.direct u)) ≤ error) :
    normAmp (V.inverse a) ≤ error + K*K*G := by
  have hK : 0 ≤ K := zero_le_one.trans hV.1
  have hdu := boundedReal_amp U.continuous.1 hu
  have ha' := boundedReal_amp V.continuous.2 ha
  have hu' := boundedReal_amp V.continuous.2 hdu
  have hDirect := (hU.2 u hu).1.trans (mul_le_mul_of_nonneg_left hNorm hK)
  have hInverse := (hV.2 _ hdu).2.trans (mul_le_mul_of_nonneg_left hDirect hK)
  rw [← mul_assoc] at hInverse
  calc
    normAmp (V.inverse a) =
        normAmp (V.inverse a - V.inverse (U.direct u) + V.inverse (U.direct u)) := by
      rw [sub_add_cancel]
    _ ≤ normAmp (V.inverse a - V.inverse (U.direct u)) +
        normAmp (V.inverse (U.direct u)) := norm_add_le_amp (amplitude_sub ha' hu') hu'
    _ ≤ error + K*K*G := add_le_add he hInverse

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
  {θ : P.box} {T : PilotPlan w P N L C}

theorem stationWriterGroup_size (W : Writer w S P A E θ L C) (hL : 0 < L)
    (β : P.box) {s : ℝ} (hs : s ∈ Icc (-W.σ) W.σ) {K G : ℝ}
    (hK : ∀ φ : P.box, ∀ t ∈ Icc 0 P.time, Geometry.TangentBound K (S [(P.z φ.val,t)]))
    (hG : stationBoundedAxesOn N b G (fun i j => (P.right θ.val θ.property).f (A.sample θ i j)))
    (i : Fin k.s) :
    2*W.σ+s ∈ Icc 0 P.time ∧ ∀ j,
      normAmp (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s j) ≤
        K * W.approximationError + K*K*G := by
  have hσ := W.length.2.2.1.1
  have ht : 2*W.σ+s ∈ Icc 0 P.time :=
    ⟨by linarith only [hσ, hs.1], by linarith only [hs.2, W.length.2.2.2]⟩
  refine ⟨ht, fun j => ?_⟩
  have hU := hK θ _ (Ioo_subset_Icc_self (stationWriter_inside W))
  have hV := hK β _ ht
  have he := stationWriterGroup_change W hL β s (zero_le_one.trans hV.1)
    (fun f hf => (hV.2 f hf).2) i j
  have hNorm := hG.synthesisBound.axis (j.1.val,j.2)
  unfold returnedGroup at he ⊢
  exact returnedAxis_size hU hV
    (dilate_valid (inv_pos.mpr hL) (stationAxis_valid W.T.skew _))
    (equatorialWriter_valid i j) hNorm he

theorem stationReaderGroup_size (D : Reader w S A T) (hL : 0 < L)
    (r : Record) (hr : r ∈ T.records) (i : StationRows.Group k A.layout.rows)
    (β : P.box) {s : ℝ} (hs : s ∈ Icc (-D.σ) D.σ) {K G : ℝ}
    (hK : ∀ φ : P.box, ∀ t ∈ Icc 0 P.time, Geometry.TangentBound K (S [(P.z φ.val,t)]))
    (hG : stationBoundedAxesOn N b G
      (fun l j => stationEquatorialReaderAxis A (T.estimate r) (l,j))) :
    D.date r i+s ∈ Icc 0 P.time ∧ ∀ j,
      normAmp (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s j) ≤
        K * D.approximationError + K*K*G := by
  have hf := (T.limits.1.trans (T.limits.2.2 0 r).1).trans_lt
    ((T.arms 0 r).forward.trans_le (T.limits.2.2 0 r).2.1)
  have hi := (D.place.2.2.2.2 r hr).1 i
  have ht : D.date r i+s ∈ Icc 0 P.time :=
    ⟨by linarith only [hf, hi.1, hs.1], by linarith only [hi.2.1, hs.2]⟩
  refine ⟨ht, fun j => ?_⟩
  have hU := hK (T.estimate r) _ (Ioo_subset_Icc_self (stationReader_inside D r hr i))
  have hV := hK β _ ht
  have he := stationReaderGroup_change D hL r hr i β s (zero_le_one.trans hV.1)
    (fun f hf => (hV.2 f hf).2) j
  have hNorm := hG.synthesisBound.axis (j.1.val,j.2)
  unfold returnedGroup at he ⊢
  exact returnedAxis_size hU hV
    (dilate_valid (inv_pos.mpr hL) (stationAxis_valid (D.frame r i).skew _))
    (equatorialReader_valid i j) hNorm he

end QG.Scalar.Measurements.Stations
