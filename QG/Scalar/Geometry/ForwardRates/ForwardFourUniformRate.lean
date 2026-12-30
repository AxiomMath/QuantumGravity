import QG.Scalar.Geometry.ForwardRates.ForwardFourAuxiliary
import QG.Scalar.Geometry.ForwardRates.ForwardFourUniformLoad
import QG.Scalar.Geometry.ForwardRates.ForwardFourPosition
import QG.Scalar.Geometry.ForwardRates.ForwardFourVelocity
import QG.Scalar.Geometry.MassVariation.MassRayUniformCanonicalLoad
import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates

/-! Uniform bounds for the actual affine rate jets in the order-six chart. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open private spatialDifferentialWord_const_smul spatialJetMemLp_three_of_two from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private phaseFourAuxiliaryIncrement_mem from QG.Scalar.Geometry.ForwardRates.ForwardFourAuxiliary
open private spatialDerivative_partialD from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates

private local instance compactAffineRatesThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι : Type*} {r : ℝ} {n : ℕ} {S : ι → Set StrongPhaseFourParameter}

local notation "U" => Metric.ball (0 : StrongPhaseFourParameter) r

private local instance compactAffineRatesUnique : Fact (UniqueDiffOn ℝ U) :=
  ⟨Metric.isOpen_ball.uniqueDiffOn⟩

private theorem uniform_constantRateJet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ι → Function3} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t, MemLp (f t) p volume ∧ lpNorm (f t) p volume ≤ C) :
    HasUniformLpRepresentative n U S p (fun t _ => f t) := by
  let P (t : ι) := (hf t).1.toLp (f t)
  have hP (t : ι) : ‖P t‖ ≤ C := by
    change ‖(hf t).1.toLp (f t)‖ ≤ C
    rw [Lp.norm_toLp,toReal_eLpNorm]
    exact (hf t).2
  have H := UniformFrechetBounds.affine (n := n) (r := r) hC P (fun t => hP t)
    (0 : StrongPhaseFourParameter →L[ℝ] SpatialLp p)
  refine ⟨fun t _ => P t, ?_, fun t _ _ => (hf t).1.coeFn_toLp⟩
  simpa only [zero_apply, add_zero] using H

private theorem uniform_linearRateJet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : StrongPhaseFourParameter →L[ℝ] SpatialLp p) {f : ι → StrongPhaseFourParameter → Function3}
    (hL : ∀ t z, z ∈ S t → ⇑(L z) =ᵐ[volume] f t z) :
    HasUniformLpRepresentative n U S p f := by
  refine ⟨fun _ => L, ?_, hL⟩
  have h := UniformFrechetBounds.affine (n := n) (r := r) le_rfl (fun _ : ι => (0 : SpatialLp p))
    (fun _ => norm_zero.le) L
  simpa only [zero_add] using h

private theorem uniformRate_add {f g : ι → StrongPhaseFourParameter → Function3}
    (hf : FourUniformRate n U S f) (hg : FourUniformRate n U S g)
    (fs : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (gs : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z)) :
    FourUniformRate n U S (fun t z => f t z + g t z) := by
  constructor
  · intro l hl
    simpa only [one_smul] using
      HasUniformLpRepresentative.word_linComb l 1 1 fs gs (hf.two l hl) (hg.two l hl)
  · intro l hl
    simpa only [one_smul] using
      HasUniformLpRepresentative.word_linComb l 1 1 fs gs (hf.three l hl) (hg.three l hl)

private theorem uniformRate_smul {f : ι → StrongPhaseFourParameter → Function3}
    (hf : FourUniformRate n U S f) (c : ℝ) : FourUniformRate n U S (fun t z => c • f t z) := by
  constructor
  · intro l hl
    refine (HasUniformLpRepresentative.const_smul c (hf.two l hl)).congr_on fun t z _ => ?_
    exact (spatialDifferentialWord_const_smul c l).symm
  · intro l hl
    refine (HasUniformLpRepresentative.const_smul c (hf.three l hl)).congr_on fun t z _ => ?_
    exact (spatialDifferentialWord_const_smul c l).symm

private theorem uniformFreeRate_word {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : ι → StrongPhaseFourParameter → Amp) (l : List Axis)
    (hp : ∀ (j : ScalarModel.Component) (k : Axis),
      HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (position (y t z) j) (l ++ [k])))
    (hv : ∀ j : ScalarModel.Component,
      HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (velocity (y t z) j) l))
    (i : RateIndex) :
    HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (freeMassRate (y t z) i) l) := by
  have pos (j : ScalarModel.Component) (k : Axis) (c : ℝ) :
      HasUniformLpRepresentative n U S p
        (fun t z => spatialDerivative (c • partialD (position (y t z) j) k) l) := by
    refine (HasUniformLpRepresentative.const_smul c (hp j k)).congr_on fun t z _ => ?_
    change _ = spatialDifferentialWord (c • partialD (position (y t z) j) k) l
    rw [spatialDifferentialWord_const_smul,
      spatialDifferentialWord_real, spatialDerivative_partialD]
  have vel (j : ScalarModel.Component) (c : ℝ) :
      HasUniformLpRepresentative n U S p
        (fun t z => spatialDerivative (c • velocity (y t z) j) l) := by
    refine (HasUniformLpRepresentative.const_smul c (hv j)).congr_on fun t z _ => ?_
    change _ = spatialDifferentialWord (c • velocity (y t z) j) l
    rw [spatialDifferentialWord_const_smul,
      spatialDifferentialWord_real]
  have zero : HasUniformLpRepresentative n U S p (fun _ _ => spatialDerivative 0 l) := by
    simp only [spatialDerivative_zero]
    exact uniform_linearRateJet (0 : StrongPhaseFourParameter →L[ℝ] SpatialLp p)
      (fun _ _ _ => Lp.coeFn_zero ℝ p volume)
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact pos (tt i j) k units.kappa
  · have e (t : ι) (z : StrongPhaseFourParameter) : freeMassRate (y t z) (.inr (.inl (i,j))) =
        units.kappa⁻¹ • velocity (y t z) (tt i j) := by
      funext x
      simp [freeMassRate, div_eq_mul_inv, mul_comm]
    simpa only [e] using vel (tt i j) units.kappa⁻¹
  · exact hv sc
  · change HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (partialD (position (y t z) sc) i) l)
    rw [show (fun t z => spatialDerivative (partialD (position (y t z) sc) i) l) =
      (fun t z => spatialDerivative (position (y t z) sc) (l ++ [i])) from
        funext fun t => funext fun z => spatialDerivative_partialD _ _ _]
    exact hp sc i
  · exact zero
  · exact zero

private theorem uniformPhaseFourFreeRate {y : ι → StrongPhaseFourParameter → Amp}
    (b : ι → Phase) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖b t‖ ≤ C)
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (y t z))
    (he : ∀ t z, z ∈ S t → b t + z.1 = coordinates 4 (y t z)) (i : RateIndex) :
    FourUniformRate n U S (fun t z => freeMassRate (y t z) i) := by
  have H : UniformFrechetBounds n U (fun t z => b t + z.1) :=
    UniformFrechetBounds.affine hC b hb (ContinuousLinearMap.fst ℝ Phase (AuxiliarySlot → ScalarCompletion 4))
  constructor
  · intro l hl
    apply uniformFreeRate_word y l _ _ i
    · intro j k
      refine HasUniformLpRepresentative.clm H
        (phaseFourPositionDerivativeLp (l ++ [k]) (by simp) (by simp; omega) j) fun t z hz => ?_
      rw [he t z hz]
      exact phaseFourPositionDerivativeLp_ae _ _ _ _ (hy t z hz)
    · intro j
      refine HasUniformLpRepresentative.clm H (phaseFourVelocityDerivativeLp l hl j) fun t z hz => ?_
      rw [he t z hz]
      exact phaseFourVelocityDerivativeLp_ae _ _ _ (hy t z hz)
  · intro l hl
    apply uniformFreeRate_word y l _ _ i
    · intro j k
      refine HasUniformLpRepresentative.clm H
        (phaseFourPositionDerivativeThree (l ++ [k]) (by simp) (by simp; omega) j) fun t z hz => ?_
      rw [he t z hz]
      exact phaseFourPositionDerivativeThree_ae _ _ _ _ (hy t z hz)
    · intro j
      refine HasUniformLpRepresentative.clm H (phaseFourVelocityDerivativeThree l hl j) fun t z hz => ?_
      rw [he t z hz]
      exact phaseFourVelocityDerivativeThree_ae _ _ _ (hy t z hz)

private theorem uniformPhaseFourAuxiliaryRate
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (q : AuxiliarySlot) (i : Axis) :
    FourUniformRate n U S (fun _ z => partialD (auxiliarySlot (fourAuxiliaryIncrement z.2) q) i) := by
  let L := (ContinuousLinearMap.proj q : (AuxiliarySlot → ScalarCompletion 4) →L[ℝ] ScalarCompletion 4) ∘L
    ContinuousLinearMap.snd ℝ Phase (AuxiliarySlot → ScalarCompletion 4)
  have rep {p : ℝ≥0∞} [Fact (1 ≤ p)] (l : List Axis) (P : ScalarCompletion 4 →L[ℝ] SpatialLp p)
      (hP : ∀ u : ScalarCompletion 4, (∀ m : ℕ, ContDiff ℝ m (⇑(dirichletValue 2 u) : Function3)) →
        ⇑(P u) =ᵐ[volume] spatialDerivative (dirichletValue 2 u) (l ++ [i])) :
      HasUniformLpRepresentative n U S p
        (fun _ z => spatialDerivative (partialD (auxiliarySlot (fourAuxiliaryIncrement z.2) q) i) l) := by
    refine uniform_linearRateJet (P ∘L L) fun t z hz => ?_
    have hq := hb t z hz q
    change ⇑(P (z.2 q)) =ᵐ[volume] _
    rw [fourAuxiliaryIncrement_slot] at hq ⊢
    rw [spatialDerivative_partialD]
    exact hP (z.2 q) hq
  exact ⟨fun l hl => rep l (fourScalarDerivativeTwo (l ++ [i]) (by simp) (by simp; omega))
      (fourScalarDerivativeTwo_smooth _ _ _),
    fun l hl => rep l (fourScalarDerivativeThree (l ++ [i]) (by simp) (by simp; omega))
      (fourScalarDerivativeThree_smooth _ _ _)⟩

/-- The actual rate jet suppliers have bounded parameter derivatives on one
completed ball for every date of the given compact set. -/
theorem continuation_phaseFourRate_uniform_of_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ) :
    let R (t : K) (z : StrongPhaseFourParameter) (i : RateIndex) := fun x =>
      (baseDensityRates units (Y t z) (phaseFourAuxiliary (A.a t) z) x).entry i
    (∀ i, FourUniformRate n (Metric.ball 0 r) S (fun t z => R t z i)) ∧
      ∀ t z, z ∈ S t → ∀ i, (∀ m : ℕ, ContDiff ℝ m (R t z i)) ∧
        (PhaseFourSchwartzAuxiliary z → SpatialJetMemLp 2 (R t z i) ∧ SpatialJetMemLp 3 (R t z i)) := by
  intro R
  obtain ⟨B₀,hB₀,hAux⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK 5
  obtain ⟨C₀,hC₀,hX⟩ := continuation_compact_xNorm_bound A hK 4
  have hcoords (t : K) : ‖coordinates 4 (A.y t)‖ ≤ C₀ :=
    (coordinates_norm_le_xNorm ((A.lift t).2.1 4)).trans (hX t t.2)
  have has (t : K) (q : AuxiliarySlot) (m : ℕ) : ContDiff ℝ m (auxiliarySlot (A.a t) q) := by
    obtain ⟨_,_,_,_,_,hstat,_⟩ := A.lift t
    exact (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 m
  have hg (t : K) (q : AuxiliarySlot) (i : Axis) : SpatialJetMemLp 2 (partialD (auxiliarySlot (A.a t) q) i) := by
    refine ⟨fun k => partialD_smooth (has t q (k+1)) i, fun l => ?_⟩
    simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using
      continuation_centre_auxiliary_spatialDerivative_memLp_two A t q (l ++ [i]) (by simp)
  let D (t : K) (i : RateIndex) : Function3 := fun x => (densityRatesDirection (A.a t) x).entry i
  let G (i : RateIndex) (l : AuxiliarySlot × Axis) (_t : K) (z : StrongPhaseFourParameter) :=
    rateGradientEntry l i • partialD (auxiliarySlot (fourAuxiliaryIncrement z.2) l.1) l.2
  let B (i : RateIndex) (t : K) (z : StrongPhaseFourParameter) := ∑ l, G i l t z
  let F (i : RateIndex) (t : K) (z : StrongPhaseFourParameter) := freeMassRate (Y t z) i
  have aMem (t : K) (i : RateIndex) : SpatialJetMemLp 2 (D t i) := by
    rw [show D t i = _ from rateDirection_eq_sum (A.a t) i]
    exact SpatialJetMemLp.sum Finset.univ fun l _ => (hg t l.1 l.2).const_smul (rateGradientEntry l i)
  have gSmooth (i : RateIndex) (l : AuxiliarySlot × Axis) (t : K) (z : StrongPhaseFourParameter)
      (hz : z ∈ S t) (m : ℕ) : ContDiff ℝ m (G i l t z) :=
    (partialD_smooth (hb t z hz l.1 (m+1)) l.2).const_smul (rateGradientEntry l i)
  have bSmooth (i : RateIndex) (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) (m : ℕ) :
      ContDiff ℝ m (B i t z) := by
    change ContDiff ℝ m (∑ l, G i l t z)
    rw [show (∑ l, G i l t z) = (fun x => ∑ l, G i l t z x) by funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum fun l _ => gSmooth i l t z hz m
  have fMem (i : RateIndex) (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) :
      SpatialJetMemLp 2 (F i t z) := freeMassRate_spatialJetMemLp_two (hy t z hz) i
  have eqRate (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) (i : RateIndex) :
      R t z i = F i t z + D t i + B i t z := by
    have hs (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (phaseFourAuxiliary (A.a t) z) q) := by
      rw [phaseFourAuxiliary_slot]
      exact ((has t q 1).differentiable one_ne_zero).add
        ((hb t z hz q 1).differentiable one_ne_zero)
    have hs' (f : Function3) (hf : f ∈ auxFields (phaseFourAuxiliary (A.a t) z)) : Differentiable ℝ f := by
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
      · exact hs (false,none)
      · exact hs (true,none)
      · exact hs (false,some j)
      · exact hs (true,some j)
    have hd (l : AuxiliarySlot × Axis) :
        partialD (auxiliarySlot (phaseFourAuxiliary (A.a t) z) l.1) l.2 =
          partialD (auxiliarySlot (A.a t) l.1) l.2 +
            partialD (auxiliarySlot (fourAuxiliaryIncrement z.2) l.1) l.2 := by
      rw [phaseFourAuxiliary_slot]
      funext x
      simp only [partialD, fderiv_add ((has t l.1 1).differentiable one_ne_zero x)
        ((hb t z hz l.1 1).differentiable one_ne_zero x),
        add_apply, Pi.add_apply]
    rw [show R t z i = F i t z + fun x => (densityRatesDirection (phaseFourAuxiliary (A.a t) z) x).entry i from
      funext (baseDensityRates_eq_free_add (hy t z hz) hs' i),
      rateDirection_eq_sum, show D t i = _ from rateDirection_eq_sum (A.a t) i]
    simp only [hd, smul_add, Finset.sum_add_distrib, B, G, add_assoc]
  refine ⟨fun i => ?_, fun t z hz i => ?_⟩
  · have aJets : FourUniformRate n (Metric.ball 0 r) S (fun t _ => D t i) := by
      have rep {p : ℝ≥0∞} [Fact (1 ≤ p)] (l : List Axis)
          (h : ∀ j : AuxiliarySlot × Axis, ∀ t : K,
            MemLp (spatialDerivative (partialD (auxiliarySlot (A.a t) j.1) j.2) l) p volume ∧
            lpNorm (spatialDerivative (partialD (auxiliarySlot (A.a t) j.1) j.2) l) p volume ≤ B₀) :
          HasUniformLpRepresentative n (Metric.ball 0 r) S p (fun t _ => spatialDerivative (D t i) l) := by
        have hterm (j : AuxiliarySlot × Axis) : HasUniformLpRepresentative n (Metric.ball 0 r) S p
            (fun t _ => spatialDerivative (rateGradientEntry j i • partialD (auxiliarySlot (A.a t) j.1) j.2) l) := by
          refine (uniform_constantRateJet hB₀ (h j) |>.const_smul (rateGradientEntry j i)).congr_on
            fun _ _ _ => (spatialDifferentialWord_const_smul _ l).symm
        refine (HasUniformLpRepresentative.spatialWord_sum l
          (fun j t _ _ m => (hg t j.1 j.2 |>.smooth m).const_smul (rateGradientEntry j i)) hterm).congr_on
            fun t _ _ => congrArg (fun f => spatialDerivative f l) (rateDirection_eq_sum (A.a t) i).symm
      have hslot (l : List Axis) (hl : l.length ≤ 4) (j : AuxiliarySlot × Axis) (t : K) :=
        (hAux t t.2 j.1 (l ++ [j.2]) (by simp; omega)).2.2 (by simp)
      exact ⟨fun l hl => rep l fun j t => by
          rw [spatialDerivative_partialD]; exact (hslot l hl j t).1,
        fun l hl => rep l fun j t => by
          rw [spatialDerivative_partialD]; exact (hslot l (by omega) j t).2⟩
    have gJets (j : AuxiliarySlot × Axis) : FourUniformRate n (Metric.ball 0 r) S (G i j) :=
      uniformRate_smul (uniformPhaseFourAuxiliaryRate hb j.1 j.2) (rateGradientEntry j i)
    have bJets : FourUniformRate n (Metric.ball 0 r) S (B i) :=
      ⟨fun l hl => HasUniformLpRepresentative.spatialWord_sum l
        (fun j t z hz => gSmooth i j t z hz) (fun j => (gJets j).two l hl),
        fun l hl => HasUniformLpRepresentative.spatialWord_sum l
          (fun j t z hz => gSmooth i j t z hz) (fun j => (gJets j).three l hl)⟩
    have fJets : FourUniformRate n (Metric.ball 0 r) S (F i) :=
      uniformPhaseFourFreeRate (fun t : K => coordinates 4 (A.y t)) hC₀ hcoords hy he i
    have h := uniformRate_add (uniformRate_add fJets aJets
      (fun t z hz => (fMem i t z hz).smooth) (fun t _ _ => (aMem t i).smooth)) bJets
      (fun t z hz => ((fMem i t z hz).add (aMem t i)).smooth) (fun t z hz => bSmooth i t z hz)
    exact ⟨fun l hl => (h.two l hl).congr_on fun t z hz =>
      congrArg (fun f => spatialDerivative f l) (eqRate t z hz i).symm,
      fun l hl => (h.three l hl).congr_on fun t z hz =>
        congrArg (fun f => spatialDerivative f l) (eqRate t z hz i).symm⟩
  · rw [eqRate t z hz i]
    have h := (fMem i t z hz).add (aMem t i)
    refine ⟨fun m => (h.smooth m).add (bSmooth i t z hz m), fun hb' => ?_⟩
    have hB : SpatialJetMemLp 2 (B i t z) := SpatialJetMemLp.sum Finset.univ fun l _ =>
      ((phaseFourAuxiliaryIncrement_mem hb' 2 l.1).direction l.2).const_smul (rateGradientEntry l i)
    exact ⟨h.add hB, spatialJetMemLp_three_of_two (h.add hB)⟩

theorem continuation_phaseFourRate_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSchwartzAuxiliary z) (n : ℕ) (r : ℝ) :
    let R (t : K) (z : StrongPhaseFourParameter) (i : RateIndex) := fun x =>
      (baseDensityRates units (Y t z) (phaseFourAuxiliary (A.a t) z) x).entry i
    (∀ i, FourUniformRate n (Metric.ball 0 r) S (fun t z => R t z i)) ∧
      ∀ t z, z ∈ S t → ∀ i, SpatialJetMemLp 2 (R t z i) ∧ SpatialJetMemLp 3 (R t z i) := by
  intro R
  obtain ⟨hR,hS⟩ := continuation_phaseFourRate_uniform_of_smooth A hK hy he
    (fun t z hz => (hb t z hz).smooth) n r
  exact ⟨hR, fun t z hz i => (hS t z hz i).2 (hb t z hz)⟩

end QG.Scalar.Geometry.Dirichlet
