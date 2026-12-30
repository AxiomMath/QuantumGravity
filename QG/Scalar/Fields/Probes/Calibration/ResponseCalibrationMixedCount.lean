import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSelectedCount
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator

/-! Selection by the original count when the orthogonal list spans several annuli. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Scalar.Microscopic

open private remainderCoherent remainderCoherent_total occupationCoefficient occupationProduct
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickBandWeight wickBandWeight_measurable wickBand_spectrum_phase wickBand_phase_pair
  wickOccupation_column_pair wickOccupationIndex
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
open private wickBand_spectator_phase_pair from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpectator
open private sharpMomentumPhase_pair from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
open private wickBand_negative_count wickBand_count_complement
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSupport
open private countMiddleEmbedding countMiddleEmbedding_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle

variable {H : Hilbert} {d : ℕ} (S : Sectors H)
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private def bandSelectedLevel (sel : Fin d → Bool) (a : Oscillator.Occupation d) : ℕ :=
  ∑ i, if sel i then a i else 0

private theorem mixed_phase_coefficient (sel : Fin d → Bool) (t : ℝ) (z : Fin d → ℂ)
    (a : Oscillator.Occupation d) :
    visitOccupationCoefficient (fun i => (if sel i then wave t 1 else 1) * z i) (wickOccupationIndex a) =
      wave t (bandSelectedLevel sel a) * visitOccupationCoefficient z (wickOccupationIndex a) := by
  have hphase (n : ℕ) : wave t 1 ^ n = wave t (n : ℝ) := by
    unfold wave
    rw [← Complex.exp_nsmul]
    congr 1
    push_cast
    ring
  have hone (i : Fin d) : occupationCoefficient ((if sel i then wave t 1 else 1) * z i) (a i) =
      wave t 1 ^ (if sel i then a i else 0) * occupationCoefficient (z i) (a i) := by
    cases sel i <;> simp [occupationCoefficient, mul_pow, mul_div_assoc]
  simp only [visitOccupationCoefficient, occupationProduct]
  rw [Finsupp.prod_fintype, Finsupp.prod_fintype]
  · change (∏ i, occupationCoefficient ((if sel i then wave t 1 else 1) * z i) (a i)) =
      wave t (bandSelectedLevel sel a) * ∏ i, occupationCoefficient (z i) (a i)
    simp_rw [hone]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hphase, bandSelectedLevel]
  · intro i
    simp [occupationCoefficient]
  · intro i
    simp [occupationCoefficient]

open private wickOccupation_total from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private wave_commute from QG.Scalar.Fields.Operators.SpectralUnion

section Band
variable {ann : Set Space3} (ha : MeasurableSet ann) (sel : Fin d → Bool)
  (hsIn : ∀ i, sel i = true → ∀ᵐ k ∂volume, k ∉ ann → e i k = 0)
  (hsOut : ∀ i, sel i = false → ∀ᵐ k ∂volume, k ∈ ann → e i k = 0)

include hsIn hsOut in
private theorem mixed_phase_pair (i : Fin d) (t : ℝ) (g : Amp) :
    pairAmp (e i) (sharpMomentumPhase (wickBandWeight ann) t g) =
      (if sel i then wave t 1 else 1) * pairAmp (e i) g := by
  cases h : sel i
  · simpa only [h, Bool.false_eq_true, ite_false, one_mul] using
      wickBand_spectator_phase_pair (g := g) t (hsOut i h)
  · simpa only [h, ite_true] using wickBand_phase_pair (g := g) t (hsIn i h)

private def mixed_phase_remainder (t : ℝ) (r : RemainderAmplitude e) : RemainderAmplitude e :=
  ⟨⟨sharpMomentumPhase (wickBandWeight ann) t r.val.val,
    sharpMomentumPhase_valid (wickBandWeight_measurable ha) t r.val.property⟩, fun i => by
    rw [mixed_phase_pair e sel hsIn hsOut i t, r.property i, mul_zero]⟩

include hsIn hsOut in
private theorem mixed_band_phase (t : ℝ) (a : Oscillator.Occupation d) (r : RemainderAmplitude e) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V a
    N.bounded (wave t) (V (remainderCoherent e S r)) =
      wave t (bandSelectedLevel sel a) •
        V (remainderCoherent e S (mixed_phase_remainder e ha sel hsIn hsOut t r)) := by
  intro N V
  let u := N.bounded (wave t) (V (remainderCoherent e S r))
  let rp := mixed_phase_remainder e ha sel hsIn hsOut t r
  let v := wave t (bandSelectedLevel sel a) • V (remainderCoherent e S rp)
  have hEq : innerSL ℂ u = innerSL ℂ v := by
    apply onTotal S.total
    rintro ⟨f,hf⟩
    change ⟪u, S.expVec f⟫_ℂ = ⟪v, S.expVec f⟫_ℂ
    dsimp only [u, v]
    rw [← ContinuousLinearMap.adjoint_inner_right, boundedAdj N (waveBB t), ← waveNeg,
      wickBand_spectrum_phase S ha (-t) hf, inner_smul_left,
      wickOccupation_column_pair S e he ho a
        (r := r) (sharpMomentumPhase_valid (wickBandWeight_measurable ha) (-t) hf),
      wickOccupation_column_pair S e he ho a (r := rp) hf]
    simp_rw [mixed_phase_pair e sel hsIn hsOut _ (-t) f]
    rw [mixed_phase_coefficient, ← mul_assoc]
    have hpair : pairAmp r.val.val (sharpMomentumPhase (wickBandWeight ann) (-t) f) =
        pairAmp rp.val.val f := by
      rw [← sharpMomentumPhase_pair (wickBandWeight ann) t r.val.val
        (sharpMomentumPhase (wickBandWeight ann) (-t) f)]
      have heq : sharpMomentumPhase (wickBandWeight ann) t
          (sharpMomentumPhase (wickBandWeight ann) (-t) f) = f := by
        funext k
        rw [sharpMomentumPhase, sharpMomentumPhase, smul_smul]
        change (wave t * wave (-t)) (wickBandWeight ann k) • f k = f k
        rw [← waveAdd, add_neg_cancel, waveZero]
        simp
      rw [heq]
      rfl
    rw [hpair, waveNeg]
    rfl
  apply ext_inner_right ℂ
  exact fun w => DFunLike.congr_fun hEq w

include hsIn hsOut in
private theorem mixed_count_law (a : Oscillator.Occupation d) (r : RemainderAmplitude e) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V a
    N.law (V (remainderCoherent e S r)) =
      (N.law (S.expVec r.val.val)).map (fun x => (bandSelectedLevel sel a : ℝ) + x) := by
  intro N V
  let u := V (remainderCoherent e S r)
  let w := S.expVec r.val.val
  let A (x : ℝ) := (bandSelectedLevel sel a : ℝ) + x
  have hA : Measurable A := measurable_const.add measurable_id
  have : IsFiniteMeasure (N.law u) := N.finite u
  have : IsFiniteMeasure (N.law w) := N.finite w
  apply waveDetermines
  intro t
  rw [← boundedDiag N (waveBB t) u, integral_map hA.aemeasurable (waveBB t).1.aestronglyMeasurable]
  have hWave (x : ℝ) : wave t (A x) = wave t (bandSelectedLevel sel a) * wave t x := by
    simp only [A, wave, mul_add, Complex.ofReal_add, Complex.exp_add]
  simp_rw [hWave]
  rw [integral_const_mul, ← boundedDiag N (waveBB t) w]
  let rp := mixed_phase_remainder e ha sel hsIn hsOut t r
  have hu : N.bounded (wave t) u =
      wave t (bandSelectedLevel sel a) • V (remainderCoherent e S rp) :=
    mixed_band_phase S e he ho ha sel hsIn hsOut t a r
  have hw : N.bounded (wave t) w = S.expVec rp.val.val :=
    wickBand_spectrum_phase S ha t r.val.property
  rw [hu, hw, inner_smul_right]
  congr 1
  exact V.inner_map_map (remainderCoherent e S r) (remainderCoherent e S rp)

include hsIn hsOut in
/-- A physical occupation column on the full list lies above the count
of its selected modes in the given annulus. Every mode outside that
annulus and the full spectator are retained. -/
theorem responseCalibration_mixed_occupation_support
    (a : Oscillator.Occupation d) (v : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    N.P (Set.Ici ((∑ i, if sel i then a i else 0 : ℕ) : ℝ))
      ((relativeEntry_wickOccupationColumns S e he ho).V a v) =
        (relativeEntry_wickOccupationColumns S e he ho).V a v := by
  intro N
  let V := ((relativeEntry_wickOccupationColumns S e he ho).V a).toContinuousLinearMap
  let P := N.P (Set.Iio (bandSelectedLevel sel a : ℝ))
  have hp : P.comp V = 0 := by
    apply onTotal (remainderCoherent_total e S)
    intro r
    change P (V (remainderCoherent e S r)) = 0
    apply (lawZero N measurableSet_Iio _).mp
    have h := mixed_count_law S e he ho ha sel hsIn hsOut a r
    change N.law (V (remainderCoherent e S r)) =
      (N.law (S.expVec r.val.val)).map (fun x => (bandSelectedLevel sel a : ℝ) + x) at h
    have hm : Measurable (fun x : ℝ => (bandSelectedLevel sel a : ℝ) + x) :=
      measurable_const.add measurable_id
    rw [h, Measure.map_apply hm measurableSet_Iio]
    convert wickBand_negative_count S ha (S.expVec r.val.val) using 2
    ext x
    simp
  have hv := DFunLike.congr_fun hp v
  change P (V v) = 0 at hv
  have hsplit := wickBand_count_complement S ha (bandSelectedLevel sel a) (V v)
  change N.P (Set.Ici (bandSelectedLevel sel a : ℝ)) (V v) + P (V v) = V v at hsplit
  rwa [hv, add_zero] at hsplit


include hsIn hsOut in
/-- The column coefficient vanishes above the original exact count in
the selected annulus of a mixed list. -/
theorem responseCalibration_mixed_selected_coeff_zero
    (n : ℕ) (v : H.E)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P {(n : ℝ)} v = v)
    (a : Oscillator.Occupation d) (hna : n < ∑ i, if sel i then a i else 0) :
    (countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a).adjoint v = 0 := by
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let V := countMiddleEmbedding (relativeEntry_wickOccupationColumns S e he ho) a
  let P := N.P {(n : ℝ)}
  let Q := N.P (Ici ((∑ i, if sel i then a i else 0 : ℕ) : ℝ))
  change P v = v at hv
  have hP : P.adjoint = P := N.symm _ (measurableSet_singleton _)
  have hEmpty : {(n : ℝ)} ∩ Ici ((∑ i, if sel i then a i else 0 : ℕ) : ℝ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_Ici, notMem_empty, iff_false]
    rintro ⟨rfl, h⟩
    exact (not_le_of_gt hna) (by exact_mod_cast h)
  apply ext_inner_left ℂ
  intro w
  change ⟪w, V.adjoint v⟫_ℂ = ⟪w, 0⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  have hQ : Q (V w) = V w :=
    responseCalibration_mixed_occupation_support S e he ho ha sel hsIn hsOut a w
  have hpw : P (V w) = 0 := calc
    _ = (P * Q) (V w) := by
      change P (V w) = P (Q (V w))
      rw [hQ]
    _ = N.P ∅ (V w) := by
      rw [← N.inter _ _ (measurableSet_singleton _) measurableSet_Ici, hEmpty]
    _ = 0 := (lawZero N MeasurableSet.empty _).mp measure_empty
  calc
    ⟪V w, v⟫_ℂ = ⟪V w, P v⟫_ℂ := by rw [hv]
    _ = ⟪P (V w), v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hP]
    _ = 0 := by rw [hpw, inner_zero_left]


include hsIn hsOut in
/-- The occupation projection commutes with every event of the original
count, including when the selected list includes other annuli. Thus a
column extracted from an exact sector belongs to that same sector. -/
theorem responseCalibration_mixed_count_column_event
    (a : Oscillator.Occupation d) {A : Set ℝ} (hA : MeasurableSet A) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let V := countMiddleEmbedding T a
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P A
    (V.comp V.adjoint).comp P = P.comp (V.comp V.adjoint) := by
  intro T V P
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let B := V.comp V.adjoint
  have hPhase (t : ℝ) : Commute B (N.bounded (wave t)) := by
    change B.comp (N.bounded (wave t)) = (N.bounded (wave t)).comp B
    apply onTotal (wickOccupation_total T)
    rintro ⟨b,w⟩
    have hCol : (B.comp (N.bounded (wave t))).comp (countMiddleEmbedding T b) =
        ((N.bounded (wave t)).comp B).comp (countMiddleEmbedding T b) := by
      apply onTotal (remainderCoherent_total e S)
      intro u
      let up := mixed_phase_remainder e ha sel hsIn hsOut t u
      have hAct (w' : T.rem.E) : B (T.V b w') = if a = b then T.V b w' else 0 := by
        change V (V.adjoint (T.V b w')) = _
        rw [countMiddleEmbedding_adjoint T a b w']
        by_cases h : a = b
        · subst b
          simp [V, countMiddleEmbedding]
        · simp [h]
      change B (N.bounded (wave t) (T.V b (remainderCoherent e S u))) =
        N.bounded (wave t) (B (T.V b (remainderCoherent e S u)))
      have hWave : N.bounded (wave t) (T.V b (remainderCoherent e S u)) =
          wave t (bandSelectedLevel sel b) • T.V b (remainderCoherent e S up) :=
        mixed_band_phase S e he ho ha sel hsIn hsOut t b u
      rw [hWave, map_smul, hAct (remainderCoherent e S up), hAct (remainderCoherent e S u)]
      by_cases h : a = b
      · rw [ite_eq_left h, ite_eq_left h, hWave]
      · rw [ite_eq_right h, ite_eq_right h, map_zero, smul_zero]
    exact DFunLike.congr_fun hCol w
  rw [show P = N.bounded (ind A) from (boundedInd N hA).symm]
  exact (wave_commute N B hPhase (indBB hA)).eq

end Band
end QG.Scalar.Fields
