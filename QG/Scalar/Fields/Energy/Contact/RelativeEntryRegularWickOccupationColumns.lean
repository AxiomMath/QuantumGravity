import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContactFloor

/-! The physical occupation columns of each distinct finite list of Wick modes. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Scalar.Microscopic

open private occupationCoefficient occupationProduct occupationVector occupationProduct_eq_zero
  remainderCoherent remainderCoherent_total visitCoordinates visitCoordinates_coherent
  modeInclusion modeInclusion_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private sharpMomentumPhase_wave sharpMomentumPhase_pair
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy

variable {H : Hilbert} {d : ℕ} (S : Sectors H)
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

private abbrev wickOccupationIndex : Oscillator.Occupation d ≃ (Fin d →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm

/-- The physical mode columns, with one occupation coordinate for each
distinct orthonormal Wick mode. The orthogonal Fock factor is unrestricted. -/
def relativeEntry_wickOccupationColumns : Columns H (Oscillator.Occupation d) where
  rem := (visitOccupationColumns S e he ho).rem
  V a := (visitOccupationColumns S e he ho).V (wickOccupationIndex a)
  orthogonal a b hab := (visitOccupationColumns S e he ho).orthogonal _ _
    (fun h => hab (wickOccupationIndex.injective h))
  total := by
    refine (visitOccupationColumns S e he ho).total.mono (Submodule.span_mono ?_)
    intro v hv
    obtain ⟨a, w, rfl⟩ := Set.mem_iUnion.mp hv
    obtain ⟨a', rfl⟩ := wickOccupationIndex.surjective a
    exact Set.mem_iUnion.mpr ⟨a', w, rfl⟩

private theorem wickOccupation_zeroVector {K : Hilbert} (v : K.E) :
    occupationVector (ι := Fin d) 0 v = lp.single (E := fun _ : Fin d →₀ ℕ => K.E) 2 0 v := by
  apply lp.ext
  funext a
  change occupationProduct (0 : Fin d → ℂ) a • v = lp.single (E := fun _ : Fin d →₀ ℕ => K.E) 2 0 v a
  by_cases ha : a = 0
  · subst a
    simp [occupationProduct]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => ha (Finsupp.support_eq_empty.mp h))
    rw [occupationProduct_eq_zero hi rfl, zero_smul, lp.single_apply_ne _ _ _ ha]

private theorem wickOccupation_zeroColumn (r : RemainderAmplitude e) :
    (visitOccupationColumns S e he ho).V 0 (remainderCoherent e S r) = S.expVec r.val.val := by
  change modeInclusion e he ho S 0 (remainderCoherent e S r) = _
  apply (visitCoordinates e he ho S).injective
  rw [modeInclusion_apply, LinearIsometryEquiv.apply_symm_apply]
  have hc := visitCoordinates_coherent e he ho S (0, r)
  simp only [physicalCoherent, map_zero, zero_add, wickOccupation_zeroVector] at hc
  exact hc.symm

private theorem wickOccupation_column_pair (a : Oscillator.Occupation d)
    (r : RemainderAmplitude e) {f : Amp} (hf : Amplitude f) :
    ⟪(relativeEntry_wickOccupationColumns S e he ho).V a (remainderCoherent e S r), S.expVec f⟫_ℂ =
      visitOccupationCoefficient (fun i => pairAmp (e i) f) (wickOccupationIndex a) *
        Complex.exp (pairAmp r.val.val f) := by
  have h := visitOccupation_allocation S e he ho f hf (wickOccupationIndex a)
    (remainderCoherent e S r)
  rw [wickOccupation_zeroColumn S e he ho r, S.coherent_pair r.val.property hf] at h
  exact h

private def wickBandWeight (ann : Set Space3) (k : Space3) : ℝ :=
  if k ∈ ann then 1 else 0

private theorem wickBandWeight_measurable {ann : Set Space3} (ha : MeasurableSet ann) :
    Measurable (wickBandWeight ann) := measurable_const.ite ha measurable_const

private theorem wickBand_phase_supported {ann : Set Space3} (t : ℝ) {f : Amp}
    (hf : ∀ᵐ k ∂volume, k ∉ ann → f k = 0) :
    sharpMomentumPhase (wickBandWeight ann) t f =ᵐ[volume] wave t 1 • f := by
  filter_upwards [hf] with k hk
  by_cases hm : k ∈ ann
  · simp [sharpMomentumPhase, wickBandWeight, hm]
  · simp [sharpMomentumPhase, wickBandWeight, hm, hk hm]

private theorem wickBand_phase_pair {ann : Set Space3} (t : ℝ) {f g : Amp}
    (hs : ∀ᵐ k ∂volume, k ∉ ann → f k = 0) :
    pairAmp f (sharpMomentumPhase (wickBandWeight ann) t g) = wave t 1 * pairAmp f g := by
  have h := sharpMomentumPhase_pair (wickBandWeight ann) t f g
  have hf' : pairAmp (sharpMomentumPhase (wickBandWeight ann) t f)
      (sharpMomentumPhase (wickBandWeight ann) t g) =
        pairAmp (wave t 1 • f) (sharpMomentumPhase (wickBandWeight ann) t g) := by
    apply integral_congr_ae
    filter_upwards [wickBand_phase_supported t hs] with k hk
    rw [hk]
  rw [hf', pair_smul_left] at h
  have hunit : wave t 1 * conj (wave t 1) = 1 := by
    rw [mul_comm]
    simpa only [waveNorm, one_pow, Complex.ofReal_one] using Complex.conj_mul' (wave t 1)
  calc
    _ = wave t 1 * (conj (wave t 1) * pairAmp f (sharpMomentumPhase (wickBandWeight ann) t g)) := by
      rw [← mul_assoc, hunit, one_mul]
    _ = _ := by rw [h]

private theorem wickBand_phase_coefficient (t : ℝ) (z : Fin d → ℂ) (a : Oscillator.Occupation d) :
    visitOccupationCoefficient (fun i => wave t 1 * z i) (wickOccupationIndex a) =
      wave t (Oscillator.level a) * visitOccupationCoefficient z (wickOccupationIndex a) := by
  have hphase (n : ℕ) : wave t 1 ^ n = wave t (n : ℝ) := by
    unfold wave
    rw [← Complex.exp_nsmul]
    congr 1
    push_cast
    ring
  have hone (i : Fin d) : occupationCoefficient (wave t 1 * z i) (a i) =
      wave t 1 ^ (a i) * occupationCoefficient (z i) (a i) := by
    simp only [occupationCoefficient, mul_pow, mul_div_assoc]
  simp only [visitOccupationCoefficient, occupationProduct]
  rw [Finsupp.prod_fintype, Finsupp.prod_fintype]
  · change (∏ i, occupationCoefficient (wave t 1 * z i) (a i)) =
      wave t (Oscillator.level a) * ∏ i, occupationCoefficient (z i) (a i)
    simp_rw [hone]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hphase, Oscillator.level]
  · intro i
    simp [occupationCoefficient]
  · intro i
    simp [occupationCoefficient]

private def wickBand_phase_remainder {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0) (t : ℝ) (r : RemainderAmplitude e) :
    RemainderAmplitude e :=
  ⟨⟨sharpMomentumPhase (wickBandWeight ann) t r.val.val,
    sharpMomentumPhase_valid (wickBandWeight_measurable ha) t r.val.property⟩, fun i => by
    rw [wickBand_phase_pair (g := r.val.val) t (hs i), r.property i, mul_zero]⟩

private theorem wickBand_spectrum_phase {ann : Set Space3} (ha : MeasurableSet ann)
    (t : ℝ) {f : Amp} (hf : Amplitude f) :
    ((relativeEntry_countBandNumber ann ha).spectral S).bounded (wave t) (S.expVec f) =
      S.expVec (sharpMomentumPhase (wickBandWeight ann) t f) :=
  sharpMomentumPhase_wave S (wickBandWeight_measurable ha) t hf

/-- The physical band-count group advances the actual coherent spectator while
multiplying the occupied part by the character of its occupation number. -/
theorem relativeEntry_wickOccupation_band_phase {ann : Set Space3} (ha : MeasurableSet ann)
    (hs : ∀ i, ∀ᵐ k ∂volume, k ∉ ann → e i k = 0) (t : ℝ)
    (a : Oscillator.Occupation d) (r : RemainderAmplitude e) :
    let N := (relativeEntry_countBandNumber ann ha).spectral S
    let V := (relativeEntry_wickOccupationColumns S e he ho).V a
    N.bounded (wave t) (V (remainderCoherent e S r)) =
      wave t (Oscillator.level a) •
        V (remainderCoherent e S (wickBand_phase_remainder e ha hs t r)) := by
  intro N V
  let u := N.bounded (wave t) (V (remainderCoherent e S r))
  let rp := wickBand_phase_remainder e ha hs t r
  let v := wave t (Oscillator.level a) • V (remainderCoherent e S rp)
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
    simp_rw [wickBand_phase_pair (g := f) (-t) (hs _)]
    rw [wickBand_phase_coefficient, ← mul_assoc]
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

end QG.Scalar.Fields
