import QG.Scalar.Geometry.MassVariation.MassRayFixedTranslationJets

/-! The exact affine value jets with independent translation of the fixed
free inputs and the fixed auxiliary entrance. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Approximation QG.ScalarModel.BH

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private spatialDifferentialWord_add spatialDifferentialWord_const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private strongRayValue_eq auxValueSlot word_sum freeMetricValues_jets test_spatialJetMemLp from
  QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets
open private freeMetricValues from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates

private local instance massRayTranslatedValueJetsLocal1 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev StrongTranslatedRayParameter := Space3 × StrongRayParameter

def translatedStrongRayFree (y w : Amp) (z : StrongTranslatedRayParameter) : Amp :=
  DS.translate (-z.1) y + z.2.1 • DS.translate (-z.1) w

def translatedStrongRayAuxiliary (a : Aux) (z : StrongTranslatedRayParameter) : Aux :=
  strongRayAuxiliary (shiftAuxFields z.1 a) z.2

private theorem freeMetricValues_shift (w : Amp) (x : Space3) :
    freeMetricValues (DS.translate (-x) w) = fun r => freeMetricValues w (r+x) := by
  funext r
  simp only [freeMetricValues, position_translate_neg]

private theorem translatedStrongRayValue_eq {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (z : StrongTranslatedRayParameter) :
    (fun x => (baseDensityValues units (translatedStrongRayFree y w z)
      (translatedStrongRayAuxiliary a z) x).coords) =
      (fun x => (baseDensityValues units y a (x+z.1)).coords) +
        z.2.1 • (fun x => freeMetricValues w (x+z.1)) +
        ∑ q, auxValueSlot q ∘ auxiliarySlot (nativeAuxiliaryIncrement z.2.2) q := by
  unfold translatedStrongRayFree translatedStrongRayAuxiliary
  rw [strongRayValue_eq (smoothEnergy_translate hy _) (smoothEnergy_translate hw _),
    freeMetricValues_shift]
  congr 1
  congr 1
  exact funext fun _ => congrArg DensityValues.coords (baseDensityValues_shift units y a _ _)

/-- The physical strong value jets depend smoothly on joint translations
of the fixed inputs, ray time, and the independent strong increments. -/
theorem translatedStrongRayValue_jets {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (hA : SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords))
    (hA₆ : ∀ l : List Axis, 0 < l.length →
      MemLp (spatialDifferentialWord (fun x => (baseDensityValues units y a x).coords) l) 6 volume)
    {U S : Set StrongTranslatedRayParameter}
    (hS : ∀ z ∈ S, z.2 ∈ SchwartzAuxiliaryParameters) (n : ℕ) :
    let V (z : StrongTranslatedRayParameter) := fun x =>
      (baseDensityValues units (translatedStrongRayFree y w z) (translatedStrongRayAuxiliary a z) x).coords
    (∀ z ∈ S, SpatialJetMemLp ∞ (V z)) ∧
    (∀ l : List Axis, l.length ≤ 5 →
      HasSmoothBoundedRepresentative n U S (fun z => spatialDifferentialWord (V z) l)) ∧
    (∀ l : List Axis, 0 < l.length → l.length ≤ 6 → ∀ L : ValueCoordinates →L[ℝ] ℝ,
      HasSmoothLpRepresentative n U S 6
        (fun z => L ∘ spatialDifferentialWord (V z) l)) := by
  intro V
  let A (x : Space3) := (baseDensityValues units y a x).coords
  let u (z : StrongTranslatedRayParameter) (q : AuxiliarySlot) :=
    auxiliarySlot (nativeAuxiliaryIncrement z.2.2) q
  let B := freeMetricValues w
  let Aₓ (z : StrongTranslatedRayParameter) := fun x => A (x+z.1)
  let Bₓ (z : StrongTranslatedRayParameter) := fun x => B (x+z.1)
  obtain ⟨hB,hB₆⟩ := freeMetricValues_jets hw
  have hu (z : StrongTranslatedRayParameter) (hz : z ∈ S) (q : AuxiliarySlot) :
      SpatialJetMemLp ∞ (u z q) := by
    obtain ⟨b,hb⟩ := hS z hz
    change SpatialJetMemLp ∞ (auxiliarySlot (nativeAuxiliaryIncrement z.2.2) q)
    rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    exact test_spatialJetMemLp ∞ (b q)
  have hU (z : StrongTranslatedRayParameter) (hz : z ∈ S) (q : AuxiliarySlot) :
      SpatialJetMemLp ∞ (auxValueSlot q ∘ u z q) := by
    refine ⟨fun m => (auxValueSlot q).contDiff.comp ((hu z hz q).smooth m), fun l => ?_⟩
    rw [spatialDifferentialWord_clm _ (hu z hz q).smooth]
    exact (auxValueSlot q).comp_memLp' ((hu z hz q).memLp l)
  have hphys (z : StrongTranslatedRayParameter) (hz : z ∈ S) : SpatialJetMemLp ∞ (V z) := by
    change SpatialJetMemLp ∞ (fun x =>
      (baseDensityValues units (translatedStrongRayFree y w z) (translatedStrongRayAuxiliary a z) x).coords)
    rw [translatedStrongRayValue_eq hy hw]
    exact ((hA.translate z.1).add ((hB.translate z.1).const_smul z.2.1)).add
      (SpatialJetMemLp.sum Finset.univ fun q _ => hU z hz q)
  have he (z : StrongTranslatedRayParameter) (hz : z ∈ S) (l : List Axis) :
      spatialDifferentialWord (V z) l = spatialDifferentialWord (Aₓ z) l +
        z.2.1 • spatialDifferentialWord (Bₓ z) l +
          ∑ q, auxValueSlot q ∘ spatialDifferentialWord (u z q) l := by
    change spatialDifferentialWord (fun x =>
      (baseDensityValues units (translatedStrongRayFree y w z) (translatedStrongRayAuxiliary a z) x).coords) l = _
    rw [translatedStrongRayValue_eq hy hw]
    rw [spatialDifferentialWord_add ((hA.translate z.1).add ((hB.translate z.1).const_smul z.2.1)).smooth
      (SpatialJetMemLp.sum Finset.univ (fun q _ => hU z hz q)).smooth,
      spatialDifferentialWord_add (hA.translate z.1).smooth ((hB.translate z.1).const_smul z.2.1).smooth,
      spatialDifferentialWord_const_smul, word_sum _ (fun q _ => (hU z hz q).smooth)]
    simp only [spatialDifferentialWord_clm _ (hu z hz _).smooth]
    rfl
  let π (q : AuxiliarySlot) : StrongTranslatedRayParameter →L[ℝ] ScalarCompletion 6 := ContinuousLinearMap.proj q ∘L
    ContinuousLinearMap.snd ℝ ℝ (AuxiliarySlot → ScalarCompletion 6) ∘L
    ContinuousLinearMap.snd ℝ Space3 StrongRayParameter
  refine ⟨hphys, ?_, ?_⟩
  · intro l hl
    obtain ⟨P,hP,hPE⟩ := exists_bounded_translate_word hA n l
    obtain ⟨Q,hQ,hQE⟩ := exists_bounded_translate_word hB n l
    let W (q : AuxiliarySlot) := (auxValueSlot q).compLeftContinuousBounded Space3 ∘L
      strongScalarDerivativeBounded l hl ∘L π q
    have hWs (q : AuxiliarySlot) : ContDiff ℝ n (fun z => W q z) := by
      change ContDiff ℝ n ⇑(W q)
      exact ContinuousLinearMap.contDiff (E := StrongTranslatedRayParameter) (F := Space3 →ᵇ ValueCoordinates) (W q)
    refine ⟨fun z => P z.1 + z.2.1 • Q z.1 + ∑ q, W q z,
      ((hP.comp contDiff_fst).contDiffOn.add
        ((contDiff_fst.comp contDiff_snd).contDiffOn.smul (hQ.comp contDiff_fst).contDiffOn)).add
        (ContDiffOn.sum fun q _ => (hWs q).contDiffOn), fun z hz => ?_⟩
    obtain ⟨b,hb⟩ := hS z hz
    have hn (q : AuxiliarySlot) : u z q = ⇑(b q) := by
      change auxiliarySlot (nativeAuxiliaryIncrement z.2.2) q = _
      rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    funext x
    change (P z.1 + z.2.1 • Q z.1 + ∑ q, W q z) x = spatialDifferentialWord (V z) l x
    rw [he z hz l]
    have hsum : (∑ q, W q z) x = ∑ q, W q z x :=
      map_sum (BoundedContinuousFunction.evalCLM ℝ x)
        (fun q : AuxiliarySlot => W q z) Finset.univ
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hsum, Function.comp_apply]
    rw [show P z.1 x = spatialDifferentialWord (Aₓ z) l x by
      simp only [Aₓ, spatialDifferentialWord_translate]; exact congrFun (hPE z.1) x,
      show Q z.1 x = spatialDifferentialWord (Bₓ z) l x by
      simp only [Bₓ, spatialDifferentialWord_translate]; exact congrFun (hQE z.1) x]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    change auxValueSlot q (strongScalarDerivativeBounded l hl (z.2.2 q) x) = _
    rw [hb, hn, spatialDifferentialWord_real, ← strongScalarDerivativeBounded_test l hl]
  · intro l hl hlen L
    obtain ⟨P,hP,hPE⟩ := exists_lp_translate_positive_word
      (fun n => L.contDiff.comp (hA.smooth n))
      (fun d hd => by rw [spatialDifferentialWord_clm L hA.smooth]; exact L.comp_memLp' (hA₆ d hd)) n l hl
    obtain ⟨Q,hQ,hQE⟩ := exists_lp_translate_positive_word
      (fun n => L.contDiff.comp (hB.smooth n))
      (fun d hd => by rw [spatialDifferentialWord_clm L hB.smooth]; exact L.comp_memLp' (hB₆ d hd)) n l hl
    let W (q : AuxiliarySlot) := (L ∘L auxValueSlot q).compLpL 6 volume ∘L
      strongScalarDerivativeSix l hlen ∘L π q
    have hWs (q : AuxiliarySlot) : ContDiff ℝ n (fun z => W q z) := by
      change ContDiff ℝ n ⇑(W q)
      exact ContinuousLinearMap.contDiff (E := StrongTranslatedRayParameter) (F := SpatialLp 6) (W q)
    refine ⟨fun z => P z.1 + z.2.1 • Q z.1 + ∑ q, W q z,
      ((hP.comp contDiff_fst).contDiffOn.add
        ((contDiff_fst.comp contDiff_snd).contDiffOn.smul (hQ.comp contDiff_fst).contDiffOn)).add
        (ContDiffOn.sum fun q _ => (hWs q).contDiffOn), fun z hz => ?_⟩
    obtain ⟨b,hb⟩ := hS z hz
    have hn (q : AuxiliarySlot) : u z q = ⇑(b q) := by
      change auxiliarySlot (nativeAuxiliaryIncrement z.2.2) q = _
      rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
    have hW (q : AuxiliarySlot) : ⇑(W q z) =ᵐ[volume]
        (L ∘ auxValueSlot q) ∘ spatialDifferentialWord (u z q) l := by
      have hT := strongScalarDerivativeSix_test l hlen (b q)
      change ⇑((L ∘L auxValueSlot q).compLpL 6 volume
        (strongScalarDerivativeSix l hlen (z.2.2 q))) =ᵐ[volume] _
      rw [hb, hn, spatialDifferentialWord_real]
      exact ((L ∘L auxValueSlot q).coeFn_compLpL
        (strongScalarDerivativeSix l hlen (includeScalar 6 (b q)))).trans
        (hT.fun_comp (L ∘ auxValueSlot q))
    filter_upwards [Lp.coeFn_add (P z.1 + z.2.1 • Q z.1) (∑ q, W q z), Lp.coeFn_add (P z.1) (z.2.1 • Q z.1),
      Lp.coeFn_smul z.2.1 (Q z.1), hPE z.1, hQE z.1, Lp.coeFn_fun_finsetSum Finset.univ (W · z),
      ae_all_iff.mpr hW] with x h₁ h₂ h₃ h₄ h₅ hsum hW
    rw [spatialDifferentialWord_clm L hA.smooth] at h₄
    rw [spatialDifferentialWord_clm L hB.smooth] at h₅
    rw [he z hz l]
    simp only [Aₓ, Bₓ, spatialDifferentialWord_translate]
    simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, h₄, h₅, hsum, hW, Function.comp_apply,
      Finset.sum_apply, map_add, map_smul, map_sum]
    rfl

end QG.Scalar.Geometry.Dirichlet
