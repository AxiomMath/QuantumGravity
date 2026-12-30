import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSquareFloor

/-! A physical occupation column is spectrally supported above its count in the active band. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic

open private remainderCoherent remainderCoherent_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBand_phase_remainder wickBand_spectrum_phase wickOccupation_zeroColumn
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

variable {H : Hilbert} {d : ℕ} (S : Sectors H)
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private theorem wickBand_count_nonnegative {ann : Set Space3} (ha : MeasurableSet ann)
    {n : ℕ} (k : Shell n) :
    0 ≤ (relativeEntry_countBandNumber ann ha).value n k := by
  change 0 ≤ ∑ i : Fin n, if k i ∈ ann then (1 : ℝ) else 0
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

private theorem wickBand_negative_count {ann : Set Space3} (ha : MeasurableSet ann)
    (v : H.E) :
    ((relativeEntry_countBandNumber ann ha).spectral S).law v (Set.Iio 0) = 0 := by
  let A := relativeEntry_countBandNumber ann ha
  apply (lawZero (A.spectral S) measurableSet_Iio v).mpr
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S (Set.Iio 0) measurableSet_Iio n v,
    S.wave_smul n (0 : ℂ) v] with k hk hz
  simp only [zero_smul] at hz
  rw [hz, hk, ite_eq_right (show A.value n k ∉ Set.Iio 0 from
    not_lt.mpr (wickBand_count_nonnegative ha k))]
  rfl

private theorem wickBand_count_law {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (a : Oscillator.Occupation d) (r : RemainderAmplitude e) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V a
    N.law (V (remainderCoherent e S r)) =
      (N.law (S.expVec r.val.val)).map (fun x => (Oscillator.level a : ℝ) + x) := by
  intro N V
  let u := V (remainderCoherent e S r)
  let w := S.expVec r.val.val
  let A (x : ℝ) := (Oscillator.level a : ℝ) + x
  have hA : Measurable A := measurable_const.add measurable_id
  have : IsFiniteMeasure (N.law u) := N.finite u
  have : IsFiniteMeasure (N.law w) := N.finite w
  apply waveDetermines
  intro t
  rw [← boundedDiag N (waveBB t) u, integral_map hA.aemeasurable (waveBB t).1.aestronglyMeasurable]
  have hWave (x : ℝ) : wave t (A x) = wave t (Oscillator.level a) * wave t x := by
    simp only [A, wave, mul_add, Complex.ofReal_add, Complex.exp_add]
  simp_rw [hWave]
  rw [integral_const_mul, ← boundedDiag N (waveBB t) w]
  let rp := wickBand_phase_remainder e ha hs t r
  have hu : N.bounded (wave t) u =
      wave t (Oscillator.level a) • V (remainderCoherent e S rp) :=
    relativeEntry_wickOccupation_band_phase S e he ho ha hs t a r
  have hw : N.bounded (wave t) w = S.expVec rp.val.val :=
    wickBand_spectrum_phase S ha t r.val.property
  rw [hu, hw, inner_smul_right]
  congr 1
  change ⟪V (remainderCoherent e S r), V (remainderCoherent e S rp)⟫_ℂ =
    ⟪S.expVec r.val.val, S.expVec rp.val.val⟫_ℂ
  exact V.inner_map_map (remainderCoherent e S r) (remainderCoherent e S rp)

private theorem wickBand_count_complement {ann : Set Space3} (ha : MeasurableSet ann)
    (c : ℝ) (v : H.E) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    N.P (Set.Ici c) v + N.P (Set.Iio c) v = v := by
  intro N
  apply S.ext
  intro n
  let A := relativeEntry_countBandNumber ann ha
  filter_upwards [S.wave_add n (N.P (Set.Ici c) v) (N.P (Set.Iio c) v),
    A.spectral_event S (Set.Ici c) measurableSet_Ici n v,
    A.spectral_event S (Set.Iio c) measurableSet_Iio n v] with k hsum hHi hLo
  rw [hsum, Pi.add_apply, hHi, hLo]
  by_cases h : c ≤ A.value n k
  · simp [Set.mem_Ici, Set.mem_Iio, h, not_lt.mpr h]
  · simp [Set.mem_Ici, Set.mem_Iio, h, lt_of_not_ge h]

/-- The required lower support in the physical band-count spectrum, for each
original finite-mode column and every vector of its completed spectator. -/
theorem relativeEntry_wickOccupation_band_support {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
    (a : Oscillator.Occupation d) (v : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    N.P (Set.Ici (Oscillator.level a : ℝ))
      ((relativeEntry_wickOccupationColumns S e he ho).V a v) =
        (relativeEntry_wickOccupationColumns S e he ho).V a v := by
  intro N
  let V := ((relativeEntry_wickOccupationColumns S e he ho).V a).toContinuousLinearMap
  let P := N.P (Set.Iio (Oscillator.level a : ℝ))
  have hp : P.comp V = 0 := by
    apply onTotal (remainderCoherent_total e S)
    intro r
    change P (V (remainderCoherent e S r)) = 0
    apply (lawZero N measurableSet_Iio _).mp
    have h := wickBand_count_law S e he ho ha hs a r
    change N.law (V (remainderCoherent e S r)) =
      (N.law (S.expVec r.val.val)).map (fun x => (Oscillator.level a : ℝ) + x) at h
    have hm : Measurable (fun x : ℝ => (Oscillator.level a : ℝ) + x) :=
      measurable_const.add measurable_id
    rw [h, Measure.map_apply hm measurableSet_Iio]
    convert wickBand_negative_count S ha (S.expVec r.val.val) using 2
    ext x
    simp
  have hv := DFunLike.congr_fun hp v
  change P (V v) = 0 at hv
  have hsplit := wickBand_count_complement S ha (Oscillator.level a) (V v)
  change N.P (Set.Ici (Oscillator.level a : ℝ)) (V v) + P (V v) = V v at hsplit
  rwa [hv, add_zero] at hsplit

end QG.Scalar.Fields
