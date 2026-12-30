import QG.Scalar.Geometry.MassVariation.MassRayUniformLoadProducts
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


variable [Fact (UniqueDiffOn ℝ U)]
/-- One value-coefficient derivative times one rate derivative. The
order-three value endpoint uses L⁶ × L³; all other terms use L∞ × L². -/
theorem three_gradient_load_term {f g : ι → X → Function3} (a b : List Axis)
    (hab : a.length + b.length ≤ 3)
    (hTop : a.length ≤ 2 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) a))
    (h₆ : a.length = 3 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) a))
    (h₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (h₃ : b.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b)) :
    HasUniformLpRepresentative n U S 2
      (fun t z x => spatialDerivative (f t z) a x * spatialDerivative (g t z) b x) := by
  by_cases ha : a.length ≤ 2
  · exact (hTop ha).mul h₂
  · let _ : ENNReal.HolderTriple 6 3 2 := holder_three_six.symm
    exact (h₆ (by omega)).mul (h₃ (by omega))

/-- One coefficient times two rate derivatives in the value load. At most
one rate uses all three spatial derivatives. The order-three coefficient case
uses L⁶ × L³ × L³. -/
theorem three_value_load_term {f g h : ι → X → Function3} (a b c : List Axis)
    (habc : a.length + b.length + c.length ≤ 3)
    (hTop : a.length ≤ 2 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) a))
    (h₆ : a.length = 3 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) a))
    (hg₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (hg₃ : b.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b))
    (hh₂ : HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (h t z) c))
    (hh₃ : c.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (h t z) c)) :
    HasUniformLpRepresentative n U S (6 / 5)
      (fun t z x => spatialDerivative (f t z) a x * spatialDerivative (g t z) b x * spatialDerivative (h t z) c x) := by
  let _ := holder_two_three
  by_cases hc : c.length ≤ 2
  · exact (three_gradient_load_term a b (by omega) hTop h₆ hg₂ hg₃).mul (hh₃ hc)
  · simpa only [mul_right_comm] using
      (three_gradient_load_term a c (by omega) hTop h₆ hh₂ hh₃).mul (hg₃ (by omega))

/-- Every ordered derivative through order three of a gradient-load monomial
has a smooth L² realization in the parameter. -/
theorem three_gradient_load_product {f g : ι → X → Function3} (a : List Axis) (ha : a.length ≤ 3)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (hTop : ∀ b : List Axis, b.length ≤ 2 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) b))
    (h₆ : ∀ b : List Axis, b.length = 3 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) b))
    (h₂ : ∀ b : List Axis, b.length ≤ 3 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (h₃ : ∀ b : List Axis, b.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b)) :
    HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (fun x => f t z x * g t z x) a) := by
  let L := productLists a
  let T (i : Fin L.length) (t : ι) (z : X) := fun x =>
    spatialDerivative (f t z) L[i].1 x * spatialDerivative (g t z) L[i].2 x
  have hT (i : Fin L.length) : HasUniformLpRepresentative n U S 2 (T i) := by
    have hl := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    change L[i].1.length + L[i].2.length = a.length at hl
    exact three_gradient_load_term L[i].1 L[i].2 (hl.trans_le ha)
      (hTop _) (h₆ _) (h₂ _ (by omega)) (h₃ _)
  obtain ⟨F,hF,hrep⟩ := HasUniformLpRepresentative.sum hT
  refine ⟨F,hF, fun t z hz => ?_⟩
  change ⇑(F t z) =ᵐ[volume] spatialDerivative (fun x => f t z x * g t z x) a
  rw [spatial_product (hf t z hz) (hg t z hz) a]
  simp_rw [sum_map_eq_finset]
  exact hrep t z hz

/-- Every ordered derivative through order three of a value-load monomial
has a smooth L^(6/5) realization in the parameter. -/
theorem three_value_load_product {f g h : ι → X → Function3} (a : List Axis) (ha : a.length ≤ 3)
    (hf : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (f t z))
    (hg : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (g t z))
    (hh : ∀ t z, z ∈ S t → ∀ m : ℕ, ContDiff ℝ m (h t z))
    (hTop : ∀ b : List Axis, b.length ≤ 2 → HasUniformLpRepresentative n U S ∞ (fun t z => spatialDerivative (f t z) b))
    (h₆ : ∀ b : List Axis, b.length = 3 → HasUniformLpRepresentative n U S 6 (fun t z => spatialDerivative (f t z) b))
    (hg₂ : ∀ b : List Axis, b.length ≤ 3 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (g t z) b))
    (hg₃ : ∀ b : List Axis, b.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (g t z) b))
    (hh₂ : ∀ b : List Axis, b.length ≤ 3 → HasUniformLpRepresentative n U S 2 (fun t z => spatialDerivative (h t z) b))
    (hh₃ : ∀ b : List Axis, b.length ≤ 2 → HasUniformLpRepresentative n U S 3 (fun t z => spatialDerivative (h t z) b)) :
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
    exact three_value_load_term (W i)[j].1 (W i)[j].2 L[i].2 (by omega) (hTop _) (h₆ _)
      (hg₂ _ (by omega)) (hg₃ _) (hh₂ _ (by omega)) (hh₃ _)
  obtain ⟨F,hF,hrep⟩ := HasUniformLpRepresentative.sum fun i => HasUniformLpRepresentative.sum (hT i)
  refine ⟨F,hF, fun t z hz => ?_⟩
  change ⇑(F t z) =ᵐ[volume] spatialDerivative (fun x => f t z x * g t z x * h t z x) a
  rw [spatial_product (fun m => (hf t z hz m).mul (hg t z hz m)) (hh t z hz) a]
  simp_rw [sum_map_eq_finset, spatial_product (hf t z hz) (hg t z hz), sum_map_eq_finset, Finset.sum_mul]
  exact hrep t z hz

end QG.Scalar.Geometry.Dirichlet
