import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
import Mathlib.MeasureTheory.Function.Holder

/-! Ordered spatial derivatives of the nonlinear canonical load monomials
in the products of Lebesgue spaces allowed by the original strong norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1400000

open private holder_nnreal holder_three_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder

abbrev SpatialLp (p : ℝ≥0∞) := Lp ℝ p (volume : Measure Space3)

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_div]⟩

private theorem holder_two_three : ENNReal.HolderTriple 2 3 (6 / 5) := by
  have he : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [← he]
  exact_mod_cast holder_nnreal 2 3 (6/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U S : Set X} {n : ℕ∞ω}

/-- A smooth parameter map into a spatial Lebesgue space, with the stated
pointwise representative on the set of parameters used for comparison. -/
def HasSmoothLpRepresentative (n : ℕ∞ω) (U S : Set X) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : X → Function3) : Prop :=
  ∃ F : X → SpatialLp p, ContDiffOn ℝ n F U ∧
    ∀ z ∈ S, ⇑(F z) =ᵐ[volume] f z

namespace HasSmoothLpRepresentative

private theorem mul {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] {f g : X → Function3}
    (hf : HasSmoothLpRepresentative n U S p f) (hg : HasSmoothLpRepresentative n U S q g) :
    HasSmoothLpRepresentative n U S r (fun z x => f z x * g z x) := by
  obtain ⟨F, hF, hFrep⟩ := hf
  obtain ⟨G, hG, hGrep⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := B.holderL (volume : Measure Space3) p q r
  refine ⟨fun z => L (F z) (G z), (L.contDiff.comp_contDiffOn hF).clm_apply hG, fun z hz => ?_⟩
  filter_upwards [B.coeFn_holder (r := r) (F z) (G z), hFrep z hz, hGrep z hz] with x hB hf hg
  simp only [L, ContinuousLinearMap.holderL_apply_apply, hB, hf, hg, B,
    ContinuousLinearMap.mul_apply']

private theorem sum {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] {f : ι → X → Function3}
    (hf : ∀ i, HasSmoothLpRepresentative n U S p (f i)) :
    HasSmoothLpRepresentative n U S p (fun z x => ∑ i, f i z x) := by
  classical
  choose F hF hrep using hf
  refine ⟨fun z => ∑ i, F i z, ContDiffOn.sum fun i _ => hF i, fun z hz => ?_⟩
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => F i z),
    ae_all_iff.mpr fun i => hrep i z hz] with x hx hy
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hy i)

end HasSmoothLpRepresentative

/-- One value-coefficient derivative times one rate derivative. The
order-six value endpoint uses L⁶ × L³; all other terms use L∞ × L². -/
theorem strong_gradient_load_term {f g : X → Function3} (a b : List Axis)
    (hab : a.length + b.length ≤ 6)
    (hTop : a.length ≤ 5 → HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) a))
    (h₆ : a.length = 6 → HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (f z) a))
    (h₂ : HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (g z) b))
    (h₃ : b.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (g z) b)) :
    HasSmoothLpRepresentative n U S 2
      (fun z x => spatialDerivative (f z) a x * spatialDerivative (g z) b x) := by
  by_cases ha : a.length ≤ 5
  · exact (hTop ha).mul h₂
  · let _ : ENNReal.HolderTriple 6 3 2 := holder_three_six.symm
    exact (h₆ (by omega)).mul (h₃ (by omega))

/-- One coefficient times two rate derivatives in the value load. At most
one rate uses all six spatial derivatives. The order-six coefficient case
uses L⁶ × L³ × L³. -/
theorem strong_value_load_term {f g h : X → Function3} (a b c : List Axis)
    (habc : a.length + b.length + c.length ≤ 6)
    (hTop : a.length ≤ 5 → HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) a))
    (h₆ : a.length = 6 → HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (f z) a))
    (hg₂ : HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (g z) b))
    (hg₃ : b.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (g z) b))
    (hh₂ : HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (h z) c))
    (hh₃ : c.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (h z) c)) :
    HasSmoothLpRepresentative n U S (6 / 5)
      (fun z x => spatialDerivative (f z) a x * spatialDerivative (g z) b x * spatialDerivative (h z) c x) := by
  let _ := holder_two_three
  by_cases hc : c.length ≤ 5
  · exact (strong_gradient_load_term a b (by omega) hTop h₆ hg₂ hg₃).mul (hh₃ hc)
  · simpa only [mul_right_comm] using
      (strong_gradient_load_term a c (by omega) hTop h₆ hh₂ hh₃).mul (hg₃ (by omega))

/-- Every ordered derivative through order six of a gradient-load monomial
has a smooth L² realization in the parameter. -/
theorem strong_gradient_load_product {f g : X → Function3} (a : List Axis) (ha : a.length ≤ 6)
    (hf : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f z))
    (hg : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (g z))
    (hTop : ∀ b : List Axis, b.length ≤ 5 → HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) b))
    (h₆ : ∀ b : List Axis, b.length = 6 → HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (f z) b))
    (h₂ : ∀ b : List Axis, b.length ≤ 6 → HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (g z) b))
    (h₃ : ∀ b : List Axis, b.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (g z) b)) :
    HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (fun x => f z x * g z x) a) := by
  let L := productLists a
  let T (i : Fin L.length) (z : X) := fun x =>
    spatialDerivative (f z) L[i].1 x * spatialDerivative (g z) L[i].2 x
  have hT (i : Fin L.length) : HasSmoothLpRepresentative n U S 2 (T i) := by
    have hl := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    change L[i].1.length + L[i].2.length = a.length at hl
    exact strong_gradient_load_term L[i].1 L[i].2 (hl.trans_le ha)
      (hTop _) (h₆ _) (h₂ _ (by omega)) (h₃ _)
  obtain ⟨F,hF,hrep⟩ := HasSmoothLpRepresentative.sum hT
  refine ⟨F,hF, fun z hz => ?_⟩
  change ⇑(F z) =ᵐ[volume] spatialDerivative (fun x => f z x * g z x) a
  rw [spatial_product (hf z hz) (hg z hz) a]
  simp_rw [sum_map_eq_finset]
  exact hrep z hz

/-- Every ordered derivative through order six of a value-load monomial
has a smooth L^(6/5) realization in the parameter. -/
theorem strong_value_load_product {f g h : X → Function3} (a : List Axis) (ha : a.length ≤ 6)
    (hf : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (f z))
    (hg : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (g z))
    (hh : ∀ z ∈ S, ∀ m : ℕ, ContDiff ℝ m (h z))
    (hTop : ∀ b : List Axis, b.length ≤ 5 → HasSmoothLpRepresentative n U S ∞ (fun z => spatialDerivative (f z) b))
    (h₆ : ∀ b : List Axis, b.length = 6 → HasSmoothLpRepresentative n U S 6 (fun z => spatialDerivative (f z) b))
    (hg₂ : ∀ b : List Axis, b.length ≤ 6 → HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (g z) b))
    (hg₃ : ∀ b : List Axis, b.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (g z) b))
    (hh₂ : ∀ b : List Axis, b.length ≤ 6 → HasSmoothLpRepresentative n U S 2 (fun z => spatialDerivative (h z) b))
    (hh₃ : ∀ b : List Axis, b.length ≤ 5 → HasSmoothLpRepresentative n U S 3 (fun z => spatialDerivative (h z) b)) :
    HasSmoothLpRepresentative n U S (6 / 5)
      (fun z => spatialDerivative (fun x => f z x * g z x * h z x) a) := by
  let L := productLists a
  let W (i : Fin L.length) := productLists L[i].1
  let T (i : Fin L.length) (j : Fin (W i).length) (z : X) := fun x =>
    spatialDerivative (f z) (W i)[j].1 x * spatialDerivative (g z) (W i)[j].2 x *
      spatialDerivative (h z) L[i].2 x
  have hT (i : Fin L.length) (j : Fin (W i).length) :
      HasSmoothLpRepresentative n U S (6 / 5) (T i j) := by
    have hl := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    have hw := (productLists_spec (List.getElem_mem (l := W i) j.isLt)).2.2
    change L[i].1.length + L[i].2.length = a.length at hl
    change (W i)[j].1.length + (W i)[j].2.length = L[i].1.length at hw
    exact strong_value_load_term (W i)[j].1 (W i)[j].2 L[i].2 (by omega) (hTop _) (h₆ _)
      (hg₂ _ (by omega)) (hg₃ _) (hh₂ _ (by omega)) (hh₃ _)
  obtain ⟨F,hF,hrep⟩ := HasSmoothLpRepresentative.sum fun i => HasSmoothLpRepresentative.sum (hT i)
  refine ⟨F,hF, fun z hz => ?_⟩
  change ⇑(F z) =ᵐ[volume] spatialDerivative (fun x => f z x * g z x * h z x) a
  rw [spatial_product (fun m => (hf z hz m).mul (hg z hz m)) (hh z hz) a]
  simp_rw [sum_map_eq_finset, spatial_product (hf z hz) (hg z hz), sum_map_eq_finset, Finset.sum_mul]
  exact hrep z hz

end QG.Scalar.Geometry.Dirichlet
