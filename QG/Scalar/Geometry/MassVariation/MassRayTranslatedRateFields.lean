import QG.Scalar.Geometry.MassVariation.MassRayTranslatedValueJets
import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

/-! The strong rate jet suppliers with simultaneous physical translation
of the fixed entrance and free direction. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private spatialJetMemLp_three_of_two spatialDifferentialWord_add
  spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private HasSmoothLpRepresentative.word_sum HasSmoothLpRepresentative.word_linComb from
  QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
open private translatedRepresentative_ae from QG.Scalar.Geometry.MassVariation.MassRayMultiplierDerivative
open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum nativeGradient_spatialJetMemLp_two from
  QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private partialD_add_right auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit

private local instance massRayTranslatedRateFieldsLocal1 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem freeMassRate_shift (x : Space3) (w : Amp) (i : RateIndex) :
    freeMassRate (DS.translate (-x) w) i = fun r => freeMassRate w i (r+x) := by
  have hp (j : ScalarModel.Component) : position (DS.translate (-x) w) j =
      fun r => position w j (r+x) := funext (position_translate_neg w j x)
  funext r
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;>
    simp only [freeMassRate, hp, partialD_add_right, velocity_translate_neg, Pi.zero_apply]

private theorem shiftRayAffine_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : Function3}
    (hf : SpatialJetMemLp p f) (hg : SpatialJetMemLp p g) (l : List Axis)
    (n : ℕ) {U S : Set StrongTranslatedRayParameter} :
    HasSmoothLpRepresentative n U S p (fun z => spatialDerivative
      ((fun x => f (x+z.1)) + z.2.1 • fun x => g (x+z.1)) l) := by
  let L := (hf.memLp l).toLp (spatialDerivative f l)
  let M := (hg.memLp l).toLp (spatialDerivative g l)
  have hL : ⇑L =ᵐ[volume] spatialDerivative f l := (hf.memLp l).coeFn_toLp
  have hM : ⇑M =ᵐ[volume] spatialDerivative g l := (hg.memLp l).coeFn_toLp
  have hLc := (hf.word l).contDiff_translate L hL n
  have hMc := (hg.word l).contDiff_translate M hM n
  refine ⟨fun z => multiplierTranslate z.1 L + z.2.1 • multiplierTranslate z.1 M,
    (hLc.comp contDiff_fst).contDiffOn.add
      ((contDiff_fst.comp contDiff_snd).contDiffOn.smul (hMc.comp contDiff_fst).contDiffOn),
    fun z _ => ?_⟩
  have he := spatialDifferentialWord_add (hf.translate z.1).smooth
    ((hg.translate z.1).const_smul z.2.1).smooth l
  rw [spatialDifferentialWord_const_smul, spatialDifferentialWord_translate, spatialDifferentialWord_translate] at he
  filter_upwards [Lp.coeFn_add (multiplierTranslate z.1 L) (z.2.1 • multiplierTranslate z.1 M),
    Lp.coeFn_smul z.2.1 (multiplierTranslate z.1 M), translatedRepresentative_ae hL z.1,
    translatedRepresentative_ae hM z.1] with x hx hs h₁ h₂
  change (multiplierTranslate z.1 L + z.2.1 • multiplierTranslate z.1 M) x = _
  simp only [← spatialDifferentialWord_real, he, hx, hs, Pi.add_apply, Pi.smul_apply, h₁, h₂]

private theorem strongRate_add_smul {n : ℕ∞ω} {U S : Set StrongTranslatedRayParameter} {f g : StrongTranslatedRayParameter → Function3}
    (hf : StrongRate n U S f) (hg : StrongRate n U S g)
    (hfs : ∀ z ∈ S, SpatialJetMemLp 2 (f z))
    (hgs : ∀ z ∈ S, SpatialJetMemLp 2 (g z)) (a b : ℝ) :
    StrongRate n U S (fun z => a • f z + b • g z) :=
  ⟨fun l hl => HasSmoothLpRepresentative.word_linComb l a b (fun z hz => (hfs z hz).smooth)
      (fun z hz => (hgs z hz).smooth) (hf.two l hl) (hg.two l hl),
    fun l hl => HasSmoothLpRepresentative.word_linComb l a b (fun z hz => (hfs z hz).smooth)
      (fun z hz => (hgs z hz).smooth) (hf.three l hl) (hg.three l hl)⟩

theorem translatedStrongRayRate_jets {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (ha : ∀ q : AuxiliarySlot, ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot a q))
    (hA : ∀ q : AuxiliarySlot, ∀ i : Axis, SpatialJetMemLp 2 (partialD (auxiliarySlot a q) i))
    {U S : Set StrongTranslatedRayParameter} (hS : ∀ z ∈ S, z.2 ∈ SchwartzAuxiliaryParameters) (n : ℕ) :
    let R (z : StrongTranslatedRayParameter) (i : RateIndex) := fun x =>
      (baseDensityRates units (translatedStrongRayFree y w z) (translatedStrongRayAuxiliary a z) x).entry i
    (∀ i, StrongRate n U S (fun z => R z i)) ∧
    ∀ z ∈ S, ∀ i, SpatialJetMemLp 2 (R z i) ∧ SpatialJetMemLp 3 (R z i) := by
  intro R
  let F₀ (i : RateIndex) : Function3 := fun x => (baseDensityRates units y a x).entry i
  let F₁ := freeMassRate w
  let G (l : AuxiliarySlot × Axis) (z : StrongTranslatedRayParameter) :=
    partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2.2) l.1) l.2
  have ha' {f : Function3} (hf : f ∈ auxFields a) : Differentiable ℝ f := by
    have H : ∃ q, auxiliarySlot a q = f := by
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
      · exact ⟨(false,none),rfl⟩
      · exact ⟨(true,none),rfl⟩
      · exact ⟨(false,some i),rfl⟩
      · exact ⟨(true,some i),rfl⟩
    obtain ⟨q,rfl⟩ := H
    exact (ha q 1).differentiable one_ne_zero
  have hF₀ (i : RateIndex) : SpatialJetMemLp 2 (F₀ i) := by
    have he : F₀ i = freeMassRate y i + fun x => (densityRatesDirection a x).entry i :=
      funext (baseDensityRates_eq_free_add hy (fun _ hf => ha' hf) i)
    rw [he, rateDirection_eq_sum]
    exact (freeMassRate_spatialJetMemLp_two hy i).add
      (SpatialJetMemLp.sum Finset.univ fun l _ => (hA l.1 l.2).const_smul (rateGradientEntry l i))
  have he (z : StrongTranslatedRayParameter) (hz : z ∈ S) (i : RateIndex) :
      R z i = (fun x => F₀ i (x+z.1)) + z.2.1 • (fun x => F₁ i (x+z.1)) +
        ∑ l, rateGradientEntry l i • G l z := by
    let a' := shiftAuxFields z.1 a
    have haₓ (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot a' q) := by
      rw [show auxiliarySlot a' q = fun x => auxiliarySlot a q (x+z.1) from
        auxiliarySlot_shiftAuxFields z.1 a q]
      exact ((ha q 1).differentiable one_ne_zero).comp (differentiable_id.add (differentiable_const z.1))
    let b := nativeAuxiliaryIncrement z.2.2
    have hb (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot b q) :=
      (nativeAuxiliaryIncrement_schwartz (hS z hz) q 1).differentiable one_ne_zero
    have hab (q : AuxiliarySlot) : auxiliarySlot (a'+b) q = auxiliarySlot a' q + auxiliarySlot b q := by
      rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
    have hab' {f : Function3} (hf : f ∈ auxFields (a'+b)) : Differentiable ℝ f := by
      have Hd (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (a'+b) q) := by
        rw [hab q]
        exact (haₓ q).add (hb q)
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
      · exact Hd (false,none)
      · exact Hd (true,none)
      · exact Hd (false,some j)
      · exact Hd (true,some j)
    have hd (l : AuxiliarySlot × Axis) :
        partialD (auxiliarySlot (a'+b) l.1) l.2 =
          partialD (auxiliarySlot a' l.1) l.2 + partialD (auxiliarySlot b l.1) l.2 := by
      rw [hab]
      funext x
      simp only [partialD, fderiv_add (haₓ l.1 x) (hb l.1 x),
        add_apply, Pi.add_apply]
    have hsum : (fun x => (densityRatesDirection (a'+b) x).entry i) =
        (fun x => (densityRatesDirection a' x).entry i) +
        (fun x => (densityRatesDirection b x).entry i) := by
      simp only [rateDirection_eq_sum, hd, smul_add, Finset.sum_add_distrib]
    have hyₓ := smoothEnergy_translate hy (-z.1)
    have hwₓ := smoothEnergy_translate hw (-z.1)
    have hfree : SmoothEnergy (translatedStrongRayFree y w z) :=
      fun m => x_add (hyₓ m) (x_smul _ (hwₓ m))
    have hstat : ∀ f ∈ auxFields a', Differentiable ℝ f := by
      intro f hf
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
      · exact haₓ (false,none)
      · exact haₓ (true,none)
      · exact haₓ (false,some j)
      · exact haₓ (true,some j)
    have hF : (fun x => F₀ i (x+z.1)) = freeMassRate (DS.translate (-z.1) y) i +
        fun x => (densityRatesDirection a' x).entry i := by
      funext x
      rw [Pi.add_apply, ← baseDensityRates_eq_free_add hyₓ hstat, baseDensityRates_shift]
    have hR : R z i = freeMassRate (translatedStrongRayFree y w z) i +
        fun x => (densityRatesDirection (a'+b) x).entry i :=
      funext (baseDensityRates_eq_free_add hfree (fun _ hf => hab' hf) i)
    have hf : freeMassRate (translatedStrongRayFree y w z) i =
        freeMassRate (DS.translate (-z.1) y) i + z.2.1 • (fun x => F₁ i (x+z.1)) := by
      unfold translatedStrongRayFree
      rw [← freeMassRate_shift]
      exact funext (freeMassRate_affine hyₓ hwₓ z.2.1 i)
    rw [hR, hf, hsum, hF, rateDirection_eq_sum b]
    abel
  let F (i : RateIndex) (z : StrongTranslatedRayParameter) :=
    (fun x => F₀ i (x+z.1)) + z.2.1 • (fun x => F₁ i (x+z.1))
  have hF (i : RateIndex) : StrongRate n U S (F i) :=
    ⟨fun l _ => shiftRayAffine_lp (hF₀ i) (freeMassRate_spatialJetMemLp_two hw i) l n,
      fun l _ => shiftRayAffine_lp (spatialJetMemLp_three_of_two (hF₀ i))
        (spatialJetMemLp_three_of_two (freeMassRate_spatialJetMemLp_two hw i)) l n⟩
  have hF₂ (i : RateIndex) (z : StrongTranslatedRayParameter) : SpatialJetMemLp 2 (F i z) :=
    ((hF₀ i).translate z.1).add (((freeMassRate_spatialJetMemLp_two hw i).translate z.1).const_smul z.2.1)
  have hG (l : AuxiliarySlot × Axis) : StrongRate n U S (G l) := by
    have h := strongRate_auxiliaryIncrement (n := n) (U := Set.univ) l.1 l.2
    have pull {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : StrongRayParameter → Function3}
        (hf : HasSmoothLpRepresentative n Set.univ SchwartzAuxiliaryParameters p f) :
        HasSmoothLpRepresentative n U S p (fun z => f z.2) := by
      obtain ⟨Z,hZ,hrep⟩ := hf
      exact ⟨fun z => Z z.2, hZ.comp contDiffOn_snd (mapsTo_univ _ _), fun z hz => hrep z.2 (hS z hz)⟩
    exact ⟨fun b hb => pull (h.two b hb), fun b hb => pull (h.three b hb)⟩
  have hG₂ (l : AuxiliarySlot × Axis) (z : StrongTranslatedRayParameter) (hz : z ∈ S) :
      SpatialJetMemLp 2 (G l z) := nativeGradient_spatialJetMemLp_two (hS z hz) l.1 l.2
  let H (i : RateIndex) (z : StrongTranslatedRayParameter) := ∑ l, rateGradientEntry l i • G l z
  have hH₂ (i : RateIndex) (z : StrongTranslatedRayParameter) (hz : z ∈ S) :
      SpatialJetMemLp 2 (H i z) :=
    SpatialJetMemLp.sum Finset.univ fun l _ => (hG₂ l z hz).const_smul (rateGradientEntry l i)
  have hH (i : RateIndex) : StrongRate n U S (H i) := by
    have hs (l : AuxiliarySlot × Axis) (z : StrongTranslatedRayParameter) (hz : z ∈ S) :=
      ((hG₂ l z hz).const_smul (rateGradientEntry l i)).smooth
    have hScale (l : AuxiliarySlot × Axis) :
        StrongRate n U S (fun z => rateGradientEntry l i • G l z) := by
      simpa only [zero_smul, add_zero] using
        strongRate_add_smul (hG l) (hG l) (hG₂ l) (hG₂ l) (rateGradientEntry l i) 0
    exact ⟨fun w hw => HasSmoothLpRepresentative.word_sum Finset.univ w (fun l _ => hs l)
        (fun l _ => (hScale l).two w hw),
      fun w hw => HasSmoothLpRepresentative.word_sum Finset.univ w (fun l _ => hs l)
        (fun l _ => (hScale l).three w hw)⟩
  constructor
  · intro i
    have hFull := strongRate_add_smul (hF i) (hH i) (fun z _ => hF₂ i z) (hH₂ i) 1 1
    have e (l : List Axis) (z : StrongTranslatedRayParameter) (hz : z ∈ S) :
        spatialDerivative ((1 : ℝ) • F i z + (1 : ℝ) • H i z) l = spatialDerivative (R z i) l := by
      rw [he z hz, one_smul, one_smul]
    exact ⟨fun l hl => (hFull.two l hl).congr_on (e l),
      fun l hl => (hFull.three l hl).congr_on (e l)⟩
  · intro z hz i
    rw [he z hz]
    have h₂ := (hF₂ i z).add (hH₂ i z hz)
    exact ⟨h₂,spatialJetMemLp_three_of_two h₂⟩

end QG.Scalar.Geometry.Dirichlet
