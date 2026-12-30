import QG.Scalar.Geometry.ForwardRates.ForwardThreeUniformLoad
import QG.Scalar.Geometry.ForwardRates.ForwardFourMomentumSobolev

/-! Product estimates in the native order-three ADM row norms. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

open private holder_three_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private spatialDerivative_partialD from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixStrongRates
open private spatialDifferentialWord_const_smul
  from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

local instance momentumThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance momentumSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U : Set E} {S : ι → Set E} [Fact (UniqueDiffOn ℝ U)]

/-- A smooth physical family has uniform parameter representatives for
each ordered spatial derivative through the fixed order. -/
structure MomentumWord (n : ℕ) (U : Set E) (S : ι → Set E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (f : ι → E → Function3) : Prop where
  smooth : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z)
  rep : ∀ l : List Axis, l.length ≤ m → HasUniformLpRepresentative n U S p
    (fun t z => spatialDerivative (f t z) l)

namespace MomentumWord

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
  {m : ℕ} {f g : ι → E → Function3}

omit [Fact (UniqueDiffOn ℝ U)] in
theorem congr_on (hf : MomentumWord n U S p m f)
    (he : ∀ t z, z ∈ S t → f t z = g t z) : MomentumWord n U S p m g :=
  ⟨fun t z hz => he t z hz ▸ hf.smooth t z hz, fun l hl => (hf.rep l hl).congr_on
    (fun t z hz => congrArg (fun h => spatialDerivative h l) (he t z hz))⟩

omit [Fact (UniqueDiffOn ℝ U)] in
theorem lower {k : ℕ} (hf : MomentumWord n U S p m f) (hk : k ≤ m) :
    MomentumWord n U S p k f :=
  ⟨hf.smooth, fun l hl => hf.rep l (hl.trans hk)⟩

theorem add (hf : MomentumWord n U S p m f) (hg : MomentumWord n U S p m g) :
    MomentumWord n U S p m (fun t z => f t z + g t z) := by
  refine ⟨fun t z hz k => (hf.smooth t z hz k).add (hg.smooth t z hz k), fun l hl => ?_⟩
  simpa only [one_smul] using
    HasUniformLpRepresentative.word_linComb l 1 1 hf.smooth hg.smooth (hf.rep l hl) (hg.rep l hl)

theorem scale (c : ℝ) (hf : MomentumWord n U S p m f) :
    MomentumWord n U S p m (fun t z => c • f t z) := by
  refine ⟨fun t z hz k => (hf.smooth t z hz k).const_smul c, fun l hl => ?_⟩
  exact ((hf.rep l hl).const_smul c).congr_on fun _ _ _ =>
    (spatialDifferentialWord_const_smul c l).symm

theorem sub (hf : MomentumWord n U S p m f) (hg : MomentumWord n U S p m g) :
    MomentumWord n U S p m (fun t z => f t z - g t z) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {I : Type} [Fintype I] {f : I → ι → E → Function3}
    (hf : ∀ i, MomentumWord n U S p m (f i)) :
    MomentumWord n U S p m (fun t z => ∑ i, f i t z) := by
  refine ⟨fun t z hz k => ?_,fun l hl => ?_⟩
  · rw [show (∑ i, f i t z) = (fun x => ∑ i, f i t z x) by funext x; rw [Finset.sum_apply]]
    exact ContDiff.sum fun i _ => (hf i).smooth t z hz k
  · exact HasUniformLpRepresentative.spatialWord_sum l (fun i => (hf i).smooth) (fun i => (hf i).rep l hl)

omit [Fact (UniqueDiffOn ℝ U)] in
theorem diff (hf : MomentumWord n U S p (m+1) f) (i : Axis) :
    MomentumWord n U S p m (fun t z => partialD (f t z) i) := by
  refine ⟨fun t z hz k => partialD_smooth (hf.smooth t z hz (k+1)) i, fun l hl => ?_⟩
  simpa only [spatialDerivative_partialD] using hf.rep (l ++ [i]) (by simp; omega)

/-- Any valid Lebesgue allocation for each Leibniz summand controls
the complete product, including mixed allocations within one word. -/
theorem mul_terms
    (hf : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (g t z))
    (ht : ∀ a b : List Axis, a.length + b.length ≤ m → HasUniformLpRepresentative n U S r
      (fun t z x => spatialDerivative (f t z) a x * spatialDerivative (g t z) b x)) :
    MomentumWord n U S r m (fun t z x => f t z x * g t z x) := by
  refine ⟨fun t z hz k => (hf t z hz k).mul (hg t z hz k),fun l hl => ?_⟩
  let W := productLists l
  let T (i : Fin W.length) (t : ι) (z : E) := fun x =>
    spatialDerivative (f t z) W[i].1 x * spatialDerivative (g t z) W[i].2 x
  have hT (i : Fin W.length) : HasUniformLpRepresentative n U S r (T i) := by
    have hw := (productLists_spec (List.getElem_mem (l := W) i.isLt)).2.2
    exact ht W[i].1 W[i].2 (hw.trans_le hl)
  refine (HasUniformLpRepresentative.sum hT).congr_on fun t z hz => ?_
  rw [spatial_product (hf t z hz) (hg t z hz) l]
  simp_rw [sum_map_eq_finset]
  rfl

theorem mul [ENNReal.HolderTriple p q r]
    (hf : MomentumWord n U S p m f) (hg : MomentumWord n U S q m g) :
    MomentumWord n U S r m (fun t z x => f t z x * g t z x) :=
  mul_terms hf.smooth hg.smooth fun a b hab => (hf.rep a (by omega)).mul (hg.rep b (by omega))

end MomentumWord

/-- First-order ADM fields retain the low L⁶ endpoint in addition to the
L² and L³ word bounds. The degree-four L² words are used when a further
spatial derivative appears in the native equations. -/
structure MomentumRate (n : ℕ) (U : Set E) (S : ι → Set E) (m : ℕ) (f : ι → E → Function3) : Prop where
  two : MomentumWord n U S 2 (m+1) f
  three : MomentumWord n U S 3 m f
  six : MomentumWord n U S 6 1 f

namespace MomentumRate

variable {m : ℕ} {f g : ι → E → Function3}

omit [Fact (UniqueDiffOn ℝ U)] in
theorem congr_on (hf : MomentumRate n U S m f)
    (he : ∀ t z, z ∈ S t → f t z = g t z) : MomentumRate n U S m g :=
  ⟨hf.two.congr_on he, hf.three.congr_on he, hf.six.congr_on he⟩

theorem of_uniformRate (hf : FourUniformRate n U S f)
    (hs : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z)) : MomentumRate n U S 3 f :=
  ⟨⟨hs,hf.two⟩,⟨hs,hf.three⟩,⟨hs,hf.six hs⟩⟩

theorem add (hf : MomentumRate n U S m f) (hg : MomentumRate n U S m g) :
    MomentumRate n U S m (fun t z => f t z + g t z) :=
  ⟨hf.two.add hg.two,hf.three.add hg.three,hf.six.add hg.six⟩

theorem sub (hf : MomentumRate n U S m f) (hg : MomentumRate n U S m g) :
    MomentumRate n U S m (fun t z => f t z - g t z) :=
  ⟨hf.two.sub hg.two,hf.three.sub hg.three,hf.six.sub hg.six⟩

theorem scale (c : ℝ) (hf : MomentumRate n U S m f) :
    MomentumRate n U S m (fun t z => c • f t z) :=
  ⟨hf.two.scale c,hf.three.scale c,hf.six.scale c⟩

theorem sum {I : Type} [Fintype I] {f : I → ι → E → Function3}
    (hf : ∀ i, MomentumRate n U S m (f i)) :
    MomentumRate n U S m (fun t z => ∑ i, f i t z) :=
  ⟨MomentumWord.sum (fun i => (hf i).two), MomentumWord.sum (fun i => (hf i).three),
    MomentumWord.sum (fun i => (hf i).six)⟩

/-- The fourth derivative on the coefficient uses L⁶ × L³. -/
theorem coefficient_mul (hf : FourUniformValueCoefficient n U S f) (hg : MomentumRate n U S 3 g)
    (hs : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z)) :
    MomentumRate n U S 3 (fun t z x => f t z x * g t z x) := by
  let C : MomentumWord n U S ∞ 3 f := ⟨hs,hf.top⟩
  refine ⟨⟨fun t z hz m => (hs t z hz m).mul (hg.two.smooth t z hz m), fun l hl => ?_⟩,
    C.mul hg.three, (C.lower (by decide : 1 ≤ 3)).mul hg.six⟩
  exact four_gradient_load_product l hl hs hg.two.smooth hf.top hf.six hg.two.rep hg.three.rep

/-- The lower chart has three L² rate words, two L³ rate words and
one L⁶ rate word obtained by the same spatial Sobolev map. -/
theorem of_threeUniformRate (hf : ThreeUniformRate n U S f)
    (hs : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z)) : MomentumRate n U S 2 f := by
  refine ⟨⟨hs,hf.two⟩,⟨hs,hf.three⟩,⟨hs,fun l hl => ?_⟩⟩
  apply uniform_spatial_sobolev_six (fun t z hz => spatial_smooth (hs t z hz) l)
  intro a ha
  have hb : (a ++ l).length ≤ 3 := by simp; omega
  simpa only [spatialDerivative, List.foldr_append] using hf.two (a ++ l) hb

/-- At order two the third coefficient derivative uses L⁶ × L³. -/
theorem three_coefficient_mul (hf : ThreeUniformValueCoefficient n U S f)
    (hg : MomentumRate n U S 2 g)
    (hs : ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f t z)) :
    MomentumRate n U S 2 (fun t z x => f t z x * g t z x) := by
  let C : MomentumWord n U S ∞ 2 f := ⟨hs,hf.top⟩
  refine ⟨⟨fun t z hz m => (hs t z hz m).mul (hg.two.smooth t z hz m), fun l hl => ?_⟩,
    C.mul hg.three, (C.lower (by decide : 1 ≤ 2)).mul hg.six⟩
  exact three_gradient_load_product l hl hs hg.two.smooth hf.top hf.six hg.two.rep hg.three.rep

/-- One of the two rate factors has at most one derivative in each
quadratic Leibniz term through order three. -/
theorem mul (hf : MomentumRate n U S m f) (hg : MomentumRate n U S m g) (hm : m ≤ 3) :
    MomentumWord n U S 2 m (fun t z x => f t z x * g t z x) := by
  apply MomentumWord.mul_terms hf.two.smooth hg.two.smooth
  intro a b hab
  by_cases ha : a.length ≤ 1
  · let _ : ENNReal.HolderTriple 6 3 2 := holder_three_six.symm
    exact (hf.six.rep a ha).mul (hg.three.rep b (by omega))
  · let _ : ENNReal.HolderTriple 3 6 2 := holder_three_six
    exact (hf.three.rep a (by omega)).mul (hg.six.rep b (by omega))

end MomentumRate

end QG.Scalar.Geometry.Dirichlet
