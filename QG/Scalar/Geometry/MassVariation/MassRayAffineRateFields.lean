import QG.Scalar.Geometry.MassVariation.MassRayStrongAffineRates
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates
import QG.Scalar.Geometry.Dirichlet.RateContraction

/-! The actual ADM rates along an affine free ray and independent
strong auxiliary increments. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

open private spatialJetMemLp_three_of_two spatialDifferentialWord_zero from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private jetRateEntry_expand from QG.Scalar.Geometry.Dirichlet.RateContraction
open private HasSmoothLpRepresentative.word_sum HasSmoothLpRepresentative.word_linComb from
  QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem freeMassRate_spatialJetMemLp_two {y : Amp} (hy : SmoothEnergy y) (i : RateIndex) :
    SpatialJetMemLp 2 (freeMassRate y i) := by
  have hp (j : ScalarModel.Component) (k : Axis) : SpatialJetMemLp 2 (partialD (position y j) k) := by
    refine ⟨fun n => partialD_smooth (position_smooth_order hy j (n+1)) k, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using (free_spatial_jets hy j (l ++ [k])).1.2 (by simp)
  have hv (j : ScalarModel.Component) : SpatialJetMemLp 2 (velocity y j) :=
    ⟨velocity_smooth_order hy j, fun l => (free_spatial_jets hy j l).2.2⟩
  have hz : SpatialJetMemLp 2 (0 : Function3) := by
    exact ⟨fun _ => contDiff_const, fun l => by rw [spatialDifferentialWord_zero]; exact MemLp.zero⟩
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact (hp (tt i j) k).const_smul units.kappa
  · convert (hv (tt i j)).const_smul units.kappa⁻¹ using 1
    funext x
    simp [freeMassRate, div_eq_mul_inv, mul_comm]
  · exact hv sc
  · exact hp sc i
  · exact hz
  · exact hz

private theorem rateDirection_eq_sum (a : Aux) (i : RateIndex) :
    (fun x => (densityRatesDirection a x).entry i) =
      ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • partialD (auxiliarySlot a l.1) l.2 := by
  funext x
  rw [← ratesOfJet_at, jetRateEntry_expand, Finset.sum_apply]
  simp only [auxiliaryJetAt, auxiliaryJet, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem nativeGradient_spatialJetMemLp_two {z : StrongRayParameter}
    (hz : z ∈ SchwartzAuxiliaryParameters) (q : AuxiliarySlot) (i : Axis) :
    SpatialJetMemLp 2 (partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) := by
  obtain ⟨b,hb⟩ := hz
  rw [nativeAuxiliaryIncrement_slot, hb q, dirichletValue_test]
  have h : SpatialJetMemLp 2 (⇑(b q)) := ⟨fun n => (b q).smooth n, fun l => by
    rw [spatialDifferentialWord_real, ← testDerivatives_apply]
    exact (testDerivatives l (b q)).memLp 2 volume⟩
  exact h.direction i

private theorem strongRate_add_smul {n : ℕ∞ω} {U : Set StrongRayParameter} {f g : StrongRayParameter → Function3}
    (hf : StrongRate n U SchwartzAuxiliaryParameters f) (hg : StrongRate n U SchwartzAuxiliaryParameters g)
    (hfs : ∀ z ∈ SchwartzAuxiliaryParameters, SpatialJetMemLp 2 (f z))
    (hgs : ∀ z ∈ SchwartzAuxiliaryParameters, SpatialJetMemLp 2 (g z)) (a b : ℝ) :
    StrongRate n U SchwartzAuxiliaryParameters (fun z => a • f z + b • g z) :=
  ⟨fun l hl => HasSmoothLpRepresentative.word_linComb l a b (fun z hz => (hfs z hz).smooth)
      (fun z hz => (hgs z hz).smooth) (hf.two l hl) (hg.two l hl),
    fun l hl => HasSmoothLpRepresentative.word_linComb l a b (fun z hz => (hfs z hz).smooth)
      (fun z hz => (hgs z hz).smooth) (hf.three l hl) (hg.three l hl)⟩

/-- The exact canonical rates use the free affine profiles and the
constant linear coefficient of each ordered spatial auxiliary derivative.
Their strong parameter regularity holds to every finite order. -/
theorem strongRayRate_jets {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    (a : Aux) (ha : ∀ q : AuxiliarySlot, ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot a q))
    (hA : ∀ q : AuxiliarySlot, ∀ i : Axis, SpatialJetMemLp 2 (partialD (auxiliarySlot a q) i))
    {U S : Set StrongRayParameter} (hS : S ⊆ SchwartzAuxiliaryParameters) (n : ℕ) :
    let R (z : StrongRayParameter) (i : RateIndex) := fun x =>
      (baseDensityRates units (y + z.1 • w) (a + nativeAuxiliaryIncrement z.2) x).entry i
    (∀ i, StrongRate n U S (fun z => R z i)) ∧
    ∀ z ∈ S, ∀ i, SpatialJetMemLp 2 (R z i) ∧ SpatialJetMemLp 3 (R z i) := by
  intro R
  let F₀ (i : RateIndex) : Function3 := fun x => (baseDensityRates units y a x).entry i
  let F₁ := freeMassRate w
  let G (l : AuxiliarySlot × Axis) (z : StrongRayParameter) :=
    partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) l.1) l.2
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
  have he (z : StrongRayParameter) (hz : z ∈ SchwartzAuxiliaryParameters) (i : RateIndex) :
      R z i = F₀ i + z.1 • F₁ i + ∑ l, rateGradientEntry l i • G l z := by
    let b := nativeAuxiliaryIncrement z.2
    have hb (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot b q) :=
      (nativeAuxiliaryIncrement_schwartz hz q 1).differentiable one_ne_zero
    have hab (q : AuxiliarySlot) : auxiliarySlot (a+b) q = auxiliarySlot a q + auxiliarySlot b q := by
      rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl
    have hab' {f : Function3} (hf : f ∈ auxFields (a+b)) : Differentiable ℝ f := by
      have Hd (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (a+b) q) := by
        rw [hab q]
        exact ((ha q 1).differentiable one_ne_zero).add (hb q)
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
      · exact Hd (false,none)
      · exact Hd (true,none)
      · exact Hd (false,some j)
      · exact Hd (true,some j)
    have hd (l : AuxiliarySlot × Axis) :
        partialD (auxiliarySlot (a+b) l.1) l.2 =
          partialD (auxiliarySlot a l.1) l.2 + partialD (auxiliarySlot b l.1) l.2 := by
      rw [hab]
      funext x
      simp only [partialD, fderiv_add (((ha l.1 1).differentiable one_ne_zero) x) (hb l.1 x),
        add_apply, Pi.add_apply]
    have hsum : (fun x => (densityRatesDirection (a+b) x).entry i) =
        (fun x => (densityRatesDirection a x).entry i) +
        (fun x => (densityRatesDirection b x).entry i) := by
      simp only [rateDirection_eq_sum, hd, smul_add, Finset.sum_add_distrib]
    have hfree : SmoothEnergy (y + z.1 • w) := fun m => x_add (hy m) (x_smul _ (hw m))
    have hF : F₀ i = freeMassRate y i + fun x => (densityRatesDirection a x).entry i :=
      funext (baseDensityRates_eq_free_add hy (fun _ hf => ha' hf) i)
    have hR : R z i = freeMassRate (y + z.1 • w) i +
        fun x => (densityRatesDirection (a+b) x).entry i :=
      funext (baseDensityRates_eq_free_add hfree (fun _ hf => hab' hf) i)
    have hf : freeMassRate (y + z.1 • w) i = freeMassRate y i + z.1 • F₁ i :=
      funext (freeMassRate_affine hy hw z.1 i)
    rw [hR, hf, hsum, hF, rateDirection_eq_sum b]
    abel
  let F (i : RateIndex) (z : StrongRayParameter) := F₀ i + z.1 • F₁ i
  have hF (i : RateIndex) : StrongRate n U SchwartzAuxiliaryParameters (F i) :=
    strongRate_rayAffine (hF₀ i) (freeMassRate_spatialJetMemLp_two hw i)
  have hF₂ (i : RateIndex) (z : StrongRayParameter) : SpatialJetMemLp 2 (F i z) :=
    (hF₀ i).add ((freeMassRate_spatialJetMemLp_two hw i).const_smul z.1)
  have hG (l : AuxiliarySlot × Axis) : StrongRate n U SchwartzAuxiliaryParameters (G l) :=
    strongRate_auxiliaryIncrement l.1 l.2
  have hG₂ (l : AuxiliarySlot × Axis) (z : StrongRayParameter) (hz : z ∈ SchwartzAuxiliaryParameters) :
      SpatialJetMemLp 2 (G l z) := nativeGradient_spatialJetMemLp_two hz l.1 l.2
  let H (i : RateIndex) (z : StrongRayParameter) := ∑ l, rateGradientEntry l i • G l z
  have hH₂ (i : RateIndex) (z : StrongRayParameter) (hz : z ∈ SchwartzAuxiliaryParameters) :
      SpatialJetMemLp 2 (H i z) :=
    SpatialJetMemLp.sum Finset.univ fun l _ => (hG₂ l z hz).const_smul (rateGradientEntry l i)
  have hH (i : RateIndex) : StrongRate n U SchwartzAuxiliaryParameters (H i) := by
    have hs (l : AuxiliarySlot × Axis) (z : StrongRayParameter) (hz : z ∈ SchwartzAuxiliaryParameters) :=
      ((hG₂ l z hz).const_smul (rateGradientEntry l i)).smooth
    have hScale (l : AuxiliarySlot × Axis) :
        StrongRate n U SchwartzAuxiliaryParameters (fun z => rateGradientEntry l i • G l z) := by
      simpa only [zero_smul, add_zero] using
        strongRate_add_smul (hG l) (hG l) (hG₂ l) (hG₂ l) (rateGradientEntry l i) 0
    exact ⟨fun w hw => HasSmoothLpRepresentative.word_sum Finset.univ w (fun l _ => hs l)
        (fun l _ => (hScale l).two w hw),
      fun w hw => HasSmoothLpRepresentative.word_sum Finset.univ w (fun l _ => hs l)
        (fun l _ => (hScale l).three w hw)⟩
  constructor
  · intro i
    have hFull := strongRate_add_smul (hF i) (hH i) (fun z _ => hF₂ i z) (hH₂ i) 1 1
    have hPack {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : StrongRayParameter → Function3}
        (h : HasSmoothLpRepresentative n U SchwartzAuxiliaryParameters p f) (l : List Axis)
        (e : ∀ z ∈ SchwartzAuxiliaryParameters, f z = spatialDerivative (R z i) l) :
        HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (R z i) l) := by
      obtain ⟨Z,hZ,hrep⟩ := h
      refine ⟨Z,hZ,fun z hz => ?_⟩
      change ⇑(Z z) =ᵐ[volume] spatialDerivative (R z i) l
      rw [← e z (hS hz)]
      exact hrep z (hS hz)
    have e (l : List Axis) (z : StrongRayParameter) (hz : z ∈ SchwartzAuxiliaryParameters) :
        spatialDerivative ((1 : ℝ) • F i z + (1 : ℝ) • H i z) l = spatialDerivative (R z i) l := by
      rw [he z hz, one_smul, one_smul]
    exact ⟨fun l hl => hPack (hFull.two l hl) l (e l),
      fun l hl => hPack (hFull.three l hl) l (e l)⟩
  · intro z hz i
    rw [he z (hS hz)]
    have h₂ := (hF₂ i z).add (hH₂ i z (hS hz))
    exact ⟨h₂,spatialJetMemLp_three_of_two h₂⟩

end QG.Scalar.Geometry.Dirichlet
