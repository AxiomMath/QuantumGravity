import QG.Scalar.Geometry.MassVariation.UniformFrechetBounds
import QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets

/-! Uniform parameter bounds for each ordered Lebesgue load term. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1400000

open private holder_three_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private holder_two_three from QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts

private local instance uniformLoadThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance uniformLoadSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance uniformLoadSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_div]⟩

variable {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {S : ι → Set X} {n : ℕ}

/-- Uniform representatives over a family of physical comparison sets on one
completed parameter domain. -/
def HasUniformLpRepresentative (n : ℕ) (U : Set X) (S : ι → Set X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : ι → X → Function3) : Prop :=
  ∃ F : ι → X → SpatialLp p, UniformFrechetBounds n U F ∧
    ∀ t z, z ∈ S t → ⇑(F t z) =ᵐ[volume] f t z

namespace HasUniformLpRepresentative

variable [Fact (UniqueDiffOn ℝ U)]

protected theorem clm {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → X → F} (hf : UniformFrechetBounds n U f) (L : F →L[ℝ] SpatialLp p)
    {g : ι → X → Function3} (hg : ∀ t z, z ∈ S t → ⇑(L (f t z)) =ᵐ[volume] g t z) :
    HasUniformLpRepresentative n U S p g :=
  ⟨fun t => L ∘ f t, hf.clm (Fact.out : UniqueDiffOn ℝ U) L, hg⟩

omit [Fact (UniqueDiffOn ℝ U)] in
theorem congr_on {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ι → X → Function3}
    (h : HasUniformLpRepresentative n U S p f) (e : ∀ t z, z ∈ S t → f t z = g t z) :
    HasUniformLpRepresentative n U S p g := by
  obtain ⟨F,hF,hrep⟩ := h
  exact ⟨F,hF,fun t z hz => e t z hz ▸ hrep t z hz⟩

/-- A common scalar multiplier acts by a continuous linear map on the load. -/
theorem const_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) {f : ι → X → Function3}
    (hf : HasUniformLpRepresentative n U S p f) :
    HasUniformLpRepresentative n U S p (fun t z => c • f t z) := by
  obtain ⟨F,hF,hrep⟩ := hf
  refine HasUniformLpRepresentative.clm hF (c • ContinuousLinearMap.id ℝ (SpatialLp p)) fun t z hz => ?_
  exact (Lp.coeFn_smul c (F t z)).trans ((hrep t z hz).mono fun x e => congrArg (c • ·) e)


theorem mul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] {f g : ι → X → Function3}
    (hf : HasUniformLpRepresentative n U S p f) (hg : HasUniformLpRepresentative n U S q g) :
    HasUniformLpRepresentative n U S r (fun t z x => f t z x * g t z x) := by
  obtain ⟨F,hF,hFrep⟩ := hf
  obtain ⟨G,hG,hGrep⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := B.holderL (volume : Measure Space3) p q r
  refine ⟨fun t z => L (F t z) (G t z), hF.bilinear hG (Fact.out : UniqueDiffOn ℝ U) L, fun t z hz => ?_⟩
  filter_upwards [B.coeFn_holder (r := r) (F t z) (G t z), hFrep t z hz, hGrep t z hz] with x hB hf hg
  simp only [L, ContinuousLinearMap.holderL_apply_apply, hB, hf, hg, B,
    ContinuousLinearMap.mul_apply']

theorem sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Type*} [Fintype α] {f : α → ι → X → Function3}
    (hf : ∀ i, HasUniformLpRepresentative n U S p (f i)) :
    HasUniformLpRepresentative n U S p (fun t z x => ∑ i, f i t z x) := by
  classical
  choose F hF hrep using hf
  refine ⟨fun t z => ∑ i, F i t z, UniformFrechetBounds.sum Finset.univ
    (fun i _ => hF i) (Fact.out : UniqueDiffOn ℝ U), fun t z hz => ?_⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => F i t z),
    ae_all_iff.mpr fun i => hrep i t z hz] with x hx hy
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hy i)

/-- Uniform linear combination used in the affine rate entries. -/
theorem add {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ι → X → Function3}
    (hf : HasUniformLpRepresentative n U S p f) (hg : HasUniformLpRepresentative n U S p g) :
    HasUniformLpRepresentative n U S p (fun t z => f t z + g t z) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨fun t z => F t z + G t z, hF.add hG (Fact.out : UniqueDiffOn ℝ U), fun t z hz =>
    (Lp.coeFn_add (F t z) (G t z)).trans ((hf t z hz).add (hg t z hz))⟩

open private spatialDifferentialWord_add spatialDifferentialWord_const_smul from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets in
theorem word_linComb {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : ι → X → Function3}
    (l : List Axis) (a b : ℝ)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (h₁ : HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (f t z) l))
    (h₂ : HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (g t z) l)) :
    HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (a • f t z + b • g t z) l) := by
  refine ((h₁.const_smul a).add (h₂.const_smul b)).congr_on fun t z hz => ?_
  exact ((spatialDifferentialWord_add (fun m => (hf t z hz m).const_smul a)
      (fun m => (hg t z hz m).const_smul b) l).trans
    (congrArg₂ (· + ·) (spatialDifferentialWord_const_smul a l)
      (spatialDifferentialWord_const_smul b l))).symm

open private word_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineValueJets in
theorem spatialWord_sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : Type} [Fintype α]
    {f : α → ι → X → Function3} (w : List Axis)
    (hs : ∀ j t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f j t z))
    (h : ∀ j, HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (f j t z) w)) :
    HasUniformLpRepresentative n U S p (fun t z => spatialDerivative (∑ j, f j t z) w) := by
  classical
  refine (HasUniformLpRepresentative.sum h).congr_on fun t z hz => ?_
  change (fun x => ∑ j, spatialDifferentialWord (f j t z) w x) =
    spatialDifferentialWord (∑ j, f j t z) w
  rw [word_sum Finset.univ (fun j _ => hs j t z hz)]
  funext x
  rw [Finset.sum_apply]


end HasUniformLpRepresentative

variable [Fact (UniqueDiffOn ℝ U)]
/-- One value-coefficient derivative times one rate derivative. The
order-six value endpoint uses L⁶ × L³; all other terms use L∞ × L². -/
theorem uniform_gradient_load_term {f g : ι → X → Function3} (a b : List Axis)
    (hab : a.length + b.length ≤ 6)
    (hTop : a.length ≤ 5 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) a))
    (h₆ : a.length = 6 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) a))
    (h₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (h₃ : b.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b)) :
    HasUniformLpRepresentative n U S 2
      (fun t z x => spatialDerivative (f t z) a x * spatialDerivative (g t z) b x) := by
  by_cases ha : a.length ≤ 5
  · exact (hTop ha).mul h₂
  · let _ : ENNReal.HolderTriple 6 3 2 := holder_three_six.symm
    exact (h₆ (by omega)).mul (h₃ (by omega))

/-- One coefficient times two rate derivatives in the value load. At most
one rate uses all six spatial derivatives. The order-six coefficient case
uses L⁶ × L³ × L³. -/
theorem uniform_value_load_term {f g h : ι → X → Function3} (a b c : List Axis)
    (habc : a.length + b.length + c.length ≤ 6)
    (hTop : a.length ≤ 5 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) a))
    (h₆ : a.length = 6 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) a))
    (hg₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (hg₃ : b.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b))
    (hh₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (h t z) c))
    (hh₃ : c.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (h t z) c)) :
    HasUniformLpRepresentative n U S (6 / 5)
      (fun t z x => spatialDerivative (f t z) a x * spatialDerivative (g t z) b x * spatialDerivative (h t z) c x) := by
  let _ := holder_two_three
  by_cases hc : c.length ≤ 5
  · exact (uniform_gradient_load_term a b (by omega) hTop h₆ hg₂ hg₃).mul (hh₃ hc)
  · simpa only [mul_right_comm] using
      (uniform_gradient_load_term a c (by omega) hTop h₆ hh₂ hh₃).mul (hg₃ (by omega))

/-- Every ordered derivative through order six of a gradient-load monomial
has a smooth L² realization in the parameter. -/
theorem uniform_gradient_load_product {f g : ι → X → Function3} (a : List Axis) (ha : a.length ≤ 6)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (hTop : ∀ b : List Axis, b.length ≤ 5 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) b))
    (h₆ : ∀ b : List Axis, b.length = 6 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) b))
    (h₂ : ∀ b : List Axis, b.length ≤ 6 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (h₃ : ∀ b : List Axis, b.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b)) :
    HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (fun x => f t z x * g t z x) a) := by
  let L := productLists a
  let T (i : Fin L.length) (t : ι) (z : X) := fun x =>
    spatialDerivative (f t z) L[i].1 x * spatialDerivative (g t z) L[i].2 x
  have hT (i : Fin L.length) : HasUniformLpRepresentative n U S 2 (T i) := by
    have hl := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    change L[i].1.length + L[i].2.length = a.length at hl
    exact uniform_gradient_load_term L[i].1 L[i].2 (hl.trans_le ha)
      (hTop _) (h₆ _) (h₂ _ (by omega)) (h₃ _)
  obtain ⟨F,hF,hrep⟩ := HasUniformLpRepresentative.sum hT
  refine ⟨F,hF, fun t z hz => ?_⟩
  change ⇑(F t z) =ᵐ[volume] spatialDerivative (fun x => f t z x * g t z x) a
  rw [spatial_product (hf t z hz) (hg t z hz) a]
  simp_rw [sum_map_eq_finset]
  exact hrep t z hz

/-- Every ordered derivative through order six of a value-load monomial
has a smooth L^(6/5) realization in the parameter. -/
theorem uniform_value_load_product {f g h : ι → X → Function3} (a : List Axis) (ha : a.length ≤ 6)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (hh : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (h t z))
    (hTop : ∀ b : List Axis, b.length ≤ 5 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) b))
    (h₆ : ∀ b : List Axis, b.length = 6 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) b))
    (hg₂ : ∀ b : List Axis, b.length ≤ 6 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (hg₃ : ∀ b : List Axis, b.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b))
    (hh₂ : ∀ b : List Axis, b.length ≤ 6 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (h t z) b))
    (hh₃ : ∀ b : List Axis, b.length ≤ 5 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (h t z) b)) :
    HasUniformLpRepresentative n U S (6 / 5)
      (fun t z => spatialDerivative (fun x => f t z x * g t z x * h t z x) a) := by
  let L := productLists a
  let W (i : Fin L.length) := productLists L[i].1
  let T (i : Fin L.length) (j : Fin (W i).length) (t : ι) (z : X) := fun x =>
    spatialDerivative (f t z) (W i)[j].1 x * spatialDerivative (g t z) (W i)[j].2 x *
      spatialDerivative (h t z) L[i].2 x
  have hT (i : Fin L.length) (j : Fin (W i).length) :
      HasUniformLpRepresentative n U S (6 / 5) (T i j) := by
    have hl := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    have hw := (productLists_spec (List.getElem_mem (l := W i) j.isLt)).2.2
    change L[i].1.length + L[i].2.length = a.length at hl
    change (W i)[j].1.length + (W i)[j].2.length = L[i].1.length at hw
    exact uniform_value_load_term (W i)[j].1 (W i)[j].2 L[i].2 (by omega) (hTop _) (h₆ _)
      (hg₂ _ (by omega)) (hg₃ _) (hh₂ _ (by omega)) (hh₃ _)
  obtain ⟨F,hF,hrep⟩ := HasUniformLpRepresentative.sum fun i => HasUniformLpRepresentative.sum (hT i)
  refine ⟨F,hF, fun t z hz => ?_⟩
  change ⇑(F t z) =ᵐ[volume] spatialDerivative (fun x => f t z x * g t z x * h t z x) a
  rw [spatial_product (fun m => (hf t z hz m).mul (hg t z hz m)) (hh t z hz) a]
  simp_rw [sum_map_eq_finset, spatial_product (hf t z hz) (hg t z hz), sum_map_eq_finset, Finset.sum_mul]
  exact hrep t z hz

end QG.Scalar.Geometry.Dirichlet
