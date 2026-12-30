import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRates
import QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

/-! The physical ADM rates on the order-six completed free and auxiliary spaces. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_const_smul spatialJetMemLp_three_of_two
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private HasSmoothLpRepresentative.const_smul HasSmoothLpRepresentative.word_linComb
  HasSmoothLpRepresentative.word_sum from QG.Scalar.Geometry.MassVariation.MassRayStrongCanonicalLoad
open private freeMassRate_spatialJetMemLp_two rateDirection_eq_sum
  from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {n : ℕ∞ω} {U S : Set X}

private theorem lpRepresentative_of_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : X → E} (hZ : ContDiff ℝ n Z)
    (L : E →L[ℝ] SpatialLp p) {f : X → Function3}
    (hL : ∀ z ∈ S, ⇑(L (Z z)) =ᵐ[volume] f z) :
    HasSmoothLpRepresentative n U S p f :=
  ⟨L ∘ Z, (L.contDiff.comp hZ).contDiffOn, hL⟩

private theorem spatialDerivative_partialD (f : Function3) (l : List Axis) (k : Axis) :
    spatialDerivative (partialD f k) l = spatialDerivative f (l ++ [k]) := by
  simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem freeRate_word {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : X → Amp) (l : List Axis)
    (hp : ∀ (j : ScalarModel.Component) (k : Axis),
      HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (position (y z) j) (l ++ [k])))
    (hv : ∀ j : ScalarModel.Component,
      HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (velocity (y z) j) l))
    (i : RateIndex) :
    HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (freeMassRate (y z) i) l) := by
  have pos (j : ScalarModel.Component) (k : Axis) (c : ℝ) :
      HasSmoothLpRepresentative n U S p
        (fun z => spatialDerivative (c • partialD (position (y z) j) k) l) := by
    refine (HasSmoothLpRepresentative.const_smul c (hp j k)).congr_on fun z _ => ?_
    change _ = spatialDifferentialWord (c • partialD (position (y z) j) k) l
    rw [spatialDifferentialWord_const_smul,
      spatialDifferentialWord_real, spatialDerivative_partialD]
  have vel (j : ScalarModel.Component) (c : ℝ) :
      HasSmoothLpRepresentative n U S p
        (fun z => spatialDerivative (c • velocity (y z) j) l) := by
    refine (HasSmoothLpRepresentative.const_smul c (hv j)).congr_on fun z _ => ?_
    change _ = spatialDifferentialWord (c • velocity (y z) j) l
    rw [spatialDifferentialWord_const_smul,
      spatialDifferentialWord_real]
  have zero : HasSmoothLpRepresentative n U S p (fun _ => spatialDerivative 0 l) := by
    simp only [spatialDerivative_zero]
    exact ⟨fun _ => 0, contDiffOn_const, fun _ _ => Lp.coeFn_zero ℝ p volume⟩
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact pos (tt i j) k units.kappa
  · have e (z : X) : freeMassRate (y z) (.inr (.inl (i,j))) =
        units.kappa⁻¹ • velocity (y z) (tt i j) := by
      funext x
      simp [freeMassRate, div_eq_mul_inv, mul_comm]
    simpa only [e] using vel (tt i j) units.kappa⁻¹
  · exact hv sc
  · change HasSmoothLpRepresentative n U S p (fun z => spatialDerivative (partialD (position (y z) sc) i) l)
    rw [show (fun z => spatialDerivative (partialD (position (y z) sc) i) l) =
      (fun z => spatialDerivative (position (y z) sc) (l ++ [i])) from
        funext fun z => spatialDerivative_partialD _ _ _]
    exact hp sc i
  · exact zero
  · exact zero

/-- Smooth maps into the completed order-six phase supply every free rate
word needed by the strong canonical residual. Physical identification
uses only the comparison set. -/
theorem phaseSixFreeRate_jets {y : X → Amp} {Z : X → Phase}
    (hZ : ContDiff ℝ n Z) (hy : ∀ z ∈ S, SmoothEnergy (y z))
    (he : ∀ z ∈ S, Z z = coordinates 6 (y z)) (i : RateIndex) :
    StrongRate n U S (fun z => freeMassRate (y z) i) := by
  constructor
  · intro l hl
    apply freeRate_word y l _ _ i
    · intro j k
      refine lpRepresentative_of_clm hZ
        (phaseSixPositionDerivativeLp (l ++ [k]) (by simp) (by simp; omega) j) fun z hz => ?_
      rw [he z hz]
      exact phaseSixPositionDerivativeLp_ae _ _ _ _ (hy z hz)
    · intro j
      refine lpRepresentative_of_clm hZ (phaseSixVelocityDerivativeLp l hl j) fun z hz => ?_
      rw [he z hz]
      exact phaseSixVelocityDerivativeLp_ae _ _ _ (hy z hz)
  · intro l hl
    apply freeRate_word y l _ _ i
    · intro j k
      refine lpRepresentative_of_clm hZ
        (phaseSixPositionDerivativeThree (l ++ [k]) (by simp) (by simp; omega) j) fun z hz => ?_
      rw [he z hz]
      exact phaseSixPositionDerivativeThree_ae _ _ _ _ (hy z hz)
    · intro j
      refine lpRepresentative_of_clm hZ (phaseSixVelocityDerivativeThree l hl j) fun z hz => ?_
      rw [he z hz]
      exact phaseSixVelocityDerivativeThree_ae _ _ _ (hy z hz)

/-- Independent completed free and auxiliary order-six increments. -/
abbrev StrongPhaseSixParameter := Phase × (AuxiliarySlot → ScalarCompletion 6)

/-- Only the auxiliary increments in the comparison are required to be Schwartz. -/
def PhaseSixSchwartzAuxiliary (z : StrongPhaseSixParameter) : Prop :=
  ∃ b : AuxiliarySlot → Test, ∀ q, z.2 q = includeScalar 6 (b q)

def phaseSixAuxiliary (a : Aux) (z : StrongPhaseSixParameter) : Aux :=
  a + nativeAuxiliaryIncrement z.2

theorem phaseSixAuxiliary_slot (a : Aux) (z : StrongPhaseSixParameter) (q : AuxiliarySlot) :
    auxiliarySlot (phaseSixAuxiliary a z) q =
      auxiliarySlot a q + auxiliarySlot (nativeAuxiliaryIncrement z.2) q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem phaseSixAuxiliaryIncrement_test {z : StrongPhaseSixParameter}
    {b : AuxiliarySlot → Test} (h : ∀ q, z.2 q = includeScalar 6 (b q)) (q : AuxiliarySlot) :
    auxiliarySlot (nativeAuxiliaryIncrement z.2) q = ⇑(b q) := by
  rw [nativeAuxiliaryIncrement_slot, h q, dirichletValue_test]

private theorem phaseSixAuxiliaryIncrement_mem {z : StrongPhaseSixParameter}
    (hz : PhaseSixSchwartzAuxiliary z) (p : ℝ≥0∞) (q : AuxiliarySlot) :
    SpatialJetMemLp p (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) := by
  obtain ⟨b,hb⟩ := hz
  rw [phaseSixAuxiliaryIncrement_test hb]
  exact ⟨fun m => (b q).smooth m, fun l => by
    rw [spatialDifferentialWord_real, ← testDerivatives_apply]
    exact (testDerivatives l (b q)).memLp p volume⟩

private theorem phaseSixAuxiliaryRate_jets {U S : Set StrongPhaseSixParameter}
    (hb : ∀ z ∈ S, PhaseSixSchwartzAuxiliary z) (q : AuxiliarySlot) (i : Axis) :
    StrongRate n U S (fun z => partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) := by
  have hπ : ContDiff ℝ n (fun z : StrongPhaseSixParameter => z.2 q) :=
    (contDiff_pi.mp contDiff_snd) q
  have rep {p : ℝ≥0∞} [Fact (1 ≤ p)] (l : List Axis) (L : ScalarCompletion 6 →L[ℝ] SpatialLp p)
      (hL : ∀ b : Test, ⇑(L (includeScalar 6 b)) =ᵐ[volume] spatialDerivative b (l ++ [i])) :
      HasSmoothLpRepresentative n U S p
        (fun z => spatialDerivative (partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) q) i) l) := by
    refine lpRepresentative_of_clm hπ L fun z hz => ?_
    obtain ⟨b,hb⟩ := hb z hz
    change ⇑(L (z.2 q)) =ᵐ[volume] _
    rw [phaseSixAuxiliaryIncrement_test hb, hb, spatialDerivative_partialD]
    exact hL (b q)
  exact ⟨fun l hl => rep l (strongScalarDerivativeTwo (l ++ [i]) (by simp) (by simp; omega))
      (strongScalarDerivativeTwo_test _ _ _),
    fun l hl => rep l (strongScalarDerivativeThree (l ++ [i]) (by simp) (by simp; omega))
      (strongScalarDerivativeThree_test _ _ _)⟩

private theorem strongRate_add {f g : X → Function3} (hf : StrongRate n U S f) (hg : StrongRate n U S g)
    (fs : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f z)) (gs : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (g z)) :
    StrongRate n U S (fun z => f z + g z) := by
  constructor
  · intro l hl
    simpa only [one_smul] using
      HasSmoothLpRepresentative.word_linComb l 1 1 fs gs (hf.two l hl) (hg.two l hl)
  · intro l hl
    simpa only [one_smul] using
      HasSmoothLpRepresentative.word_linComb l 1 1 fs gs (hf.three l hl) (hg.three l hl)

private theorem strongRate_smul {f : X → Function3} (hf : StrongRate n U S f) (c : ℝ) :
    StrongRate n U S (fun z => c • f z) := by
  constructor
  · intro l hl
    refine (HasSmoothLpRepresentative.const_smul c (hf.two l hl)).congr_on fun z _ => ?_
    exact (spatialDifferentialWord_const_smul c l).symm
  · intro l hl
    refine (HasSmoothLpRepresentative.const_smul c (hf.three l hl)).congr_on fun z _ => ?_
    exact (spatialDifferentialWord_const_smul c l).symm

/-- The actual rates of a smooth physical input agree with order-six jet
suppliers on the full completed product space. -/
theorem phaseSixRate_jets {Y : StrongPhaseSixParameter → Amp} {U S : Set StrongPhaseSixParameter}
    (y : Amp) (a : Aux) (hy : ∀ z ∈ S, SmoothEnergy (Y z))
    (he : ∀ z ∈ S, coordinates 6 y + z.1 = coordinates 6 (Y z))
    (ha : ∀ q : AuxiliarySlot, ∀ i : Axis, SpatialJetMemLp 2 (partialD (auxiliarySlot a q) i))
    (has : ∀ q : AuxiliarySlot, ∀ m : ℕ, ContDiff ℝ m (auxiliarySlot a q))
    (hb : ∀ z ∈ S, PhaseSixSchwartzAuxiliary z) (n : ℕ) :
    let R (z : StrongPhaseSixParameter) (i : RateIndex) := fun x =>
      (baseDensityRates units (Y z) (phaseSixAuxiliary a z) x).entry i
    (∀ i, StrongRate n U S (fun z => R z i)) ∧
      ∀ z ∈ S, ∀ i, SpatialJetMemLp 2 (R z i) ∧ SpatialJetMemLp 3 (R z i) := by
  intro R
  let A (i : RateIndex) : Function3 := fun x => (densityRatesDirection a x).entry i
  let G (i : RateIndex) (l : AuxiliarySlot × Axis) (z : StrongPhaseSixParameter) :=
    rateGradientEntry l i • partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) l.1) l.2
  let B (i : RateIndex) (z : StrongPhaseSixParameter) := ∑ l, G i l z
  let F (i : RateIndex) (z : StrongPhaseSixParameter) := freeMassRate (Y z) i
  have aMem (i : RateIndex) : SpatialJetMemLp 2 (A i) := by
    rw [show A i = _ from rateDirection_eq_sum a i]
    exact SpatialJetMemLp.sum Finset.univ fun l _ => (ha l.1 l.2).const_smul (rateGradientEntry l i)
  have gMem (i : RateIndex) (l : AuxiliarySlot × Axis) (z : StrongPhaseSixParameter) (hz : z ∈ S) :
      SpatialJetMemLp 2 (G i l z) :=
    ((phaseSixAuxiliaryIncrement_mem (hb z hz) 2 l.1).direction l.2).const_smul (rateGradientEntry l i)
  have bMem (i : RateIndex) (z : StrongPhaseSixParameter) (hz : z ∈ S) :
      SpatialJetMemLp 2 (B i z) :=
    SpatialJetMemLp.sum Finset.univ fun l _ => gMem i l z hz
  have fMem (i : RateIndex) (z : StrongPhaseSixParameter) (hz : z ∈ S) :
      SpatialJetMemLp 2 (F i z) := freeMassRate_spatialJetMemLp_two (hy z hz) i
  have eqRate (z : StrongPhaseSixParameter) (hz : z ∈ S) (i : RateIndex) :
      R z i = F i z + A i + B i z := by
    have hs (q : AuxiliarySlot) : Differentiable ℝ (auxiliarySlot (phaseSixAuxiliary a z) q) := by
      rw [phaseSixAuxiliary_slot]
      exact ((has q 1).differentiable one_ne_zero).add
        (((phaseSixAuxiliaryIncrement_mem (hb z hz) 2 q).smooth 1).differentiable one_ne_zero)
    have hs' (f : Function3) (hf : f ∈ auxFields (phaseSixAuxiliary a z)) : Differentiable ℝ f := by
      simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
      rcases hf with ((rfl | rfl) | ⟨j,rfl⟩) | ⟨j,rfl⟩
      · exact hs (false,none)
      · exact hs (true,none)
      · exact hs (false,some j)
      · exact hs (true,some j)
    have hd (l : AuxiliarySlot × Axis) :
        partialD (auxiliarySlot (phaseSixAuxiliary a z) l.1) l.2 =
          partialD (auxiliarySlot a l.1) l.2 +
            partialD (auxiliarySlot (nativeAuxiliaryIncrement z.2) l.1) l.2 := by
      rw [phaseSixAuxiliary_slot]
      funext x
      simp only [partialD, fderiv_add ((has l.1 1).differentiable one_ne_zero x)
        (((phaseSixAuxiliaryIncrement_mem (hb z hz) 2 l.1).smooth 1).differentiable one_ne_zero x),
        add_apply, Pi.add_apply]
    rw [show R z i = F i z + fun x => (densityRatesDirection (phaseSixAuxiliary a z) x).entry i from
      funext (baseDensityRates_eq_free_add (hy z hz) hs' i),
      rateDirection_eq_sum, show A i = _ from rateDirection_eq_sum a i]
    simp only [hd, smul_add, Finset.sum_add_distrib, B, G, add_assoc]
  refine ⟨fun i => ?_, fun z hz i => ?_⟩
  · have aJets : StrongRate n U S (fun _ => A i) := by
      have rep {p : ℝ≥0∞} [Fact (1 ≤ p)] (h : SpatialJetMemLp p (A i)) (l : List Axis) :
          HasSmoothLpRepresentative n U S p (fun _ => spatialDerivative (A i) l) :=
        ⟨fun _ => (h.memLp l).toLp _, contDiffOn_const, fun _ _ => (h.memLp l).coeFn_toLp⟩
      exact ⟨fun l _ => rep (aMem i) l, fun l _ => rep (spatialJetMemLp_three_of_two (aMem i)) l⟩
    have gJets (l : AuxiliarySlot × Axis) : StrongRate n U S (G i l) :=
      strongRate_smul (phaseSixAuxiliaryRate_jets hb l.1 l.2) (rateGradientEntry l i)
    have bJets : StrongRate n U S (B i) :=
      ⟨fun l hl => HasSmoothLpRepresentative.word_sum Finset.univ l
        (fun j _ z hz => (gMem i j z hz).smooth) (fun j _ => (gJets j).two l hl),
        fun l hl => HasSmoothLpRepresentative.word_sum Finset.univ l
          (fun j _ z hz => (gMem i j z hz).smooth) (fun j _ => (gJets j).three l hl)⟩
    have fJets : StrongRate n U S (F i) :=
      phaseSixFreeRate_jets (contDiff_const.add contDiff_fst) hy he i
    have h := strongRate_add (strongRate_add fJets aJets
      (fun z hz => (fMem i z hz).smooth) (fun _ _ => (aMem i).smooth)) bJets
      (fun z hz => ((fMem i z hz).add (aMem i)).smooth) (fun z hz => (bMem i z hz).smooth)
    exact ⟨fun l hl => (h.two l hl).congr_on fun z hz =>
      congrArg (fun f => spatialDerivative f l) (eqRate z hz i).symm,
      fun l hl => (h.three l hl).congr_on fun z hz =>
        congrArg (fun f => spatialDerivative f l) (eqRate z hz i).symm⟩
  · rw [eqRate z hz i]
    have h := ((fMem i z hz).add (aMem i)).add (bMem i z hz)
    exact ⟨h, spatialJetMemLp_three_of_two h⟩

end QG.Scalar.Geometry.Dirichlet
