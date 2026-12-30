import QG.Geometry.Constraints.CutoffApproximation
import QG.Geometry.Constraints.Weights

/-! Ordered spatial Sobolev jets and closure under pointwise algebra. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry

/-- A smooth function whose ordered spatial derivatives through `s` belong
to the indicated Lebesgue space on `Space3`. -/
structure SpatialLpJets (p : ℝ≥0∞) (s : ℕ) (f : Function3) : Prop where
  smooth (n : ℕ) : ContDiff ℝ n f
  mem (a : List Axis) (ha : a.length ≤ s) : MemLp (spatialDerivative f a) p volume

namespace SpatialLpJets

variable {p : ℝ≥0∞} {s t : ℕ} {f g : Function3}

theorem value (hf : SpatialLpJets p s f) : MemLp f p volume := hf.mem [] (by simp)

theorem lower (hf : SpatialLpJets p s f) (h : t ≤ s) : SpatialLpJets p t f :=
  ⟨hf.smooth, fun a ha => hf.mem a (ha.trans h)⟩

theorem diff (hf : SpatialLpJets p (s + 1) f) (i : Axis) : SpatialLpJets p s (partialD f i) := by
  refine ⟨fun n => partialD_smooth (hf.smooth (n + 1)) i, fun a ha => ?_⟩
  simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
    hf.mem (a ++ [i]) (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using ha)

theorem of_value_diff (hs : ∀ n : ℕ, ContDiff ℝ n f) (hv : MemLp f p volume)
    (hd : ∀ i : Axis, SpatialLpJets p s (partialD f i)) : SpatialLpJets p (s + 1) f := by
  refine ⟨hs, fun a ha => ?_⟩
  rcases a.eq_nil_or_concat' with rfl | ⟨a, i, rfl⟩
  · exact hv
  · simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
      (hd i).mem a (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using ha)

private theorem add_spatial (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (a : List Axis) : spatialDerivative (fun x => f x + g x) a =
      fun x => spatialDerivative f a x + spatialDerivative g a x := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative (fun x => f x + g x) a) i = _
    rw [ih]
    funext x
    simp only [spatialDerivative, List.foldr_cons]
    change fderiv ℝ (fun x => spatialDerivative f a x + spatialDerivative g a x) x (axis i) = _
    rw [fderiv_fun_add ((spatial_smooth hf a 1).differentiable one_ne_zero x)
      ((spatial_smooth hg a 1).differentiable one_ne_zero x)]
    rfl

private theorem sub_spatial (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    (a : List Axis) : spatialDerivative (fun x => f x - g x) a =
      fun x => spatialDerivative f a x - spatialDerivative g a x := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    change partialD (spatialDerivative (fun x => f x - g x) a) i = _
    rw [ih]
    funext x
    simp only [spatialDerivative, List.foldr_cons]
    change fderiv ℝ (fun x => spatialDerivative f a x - spatialDerivative g a x) x (axis i) = _
    rw [fderiv_fun_sub ((spatial_smooth hf a 1).differentiable one_ne_zero x)
      ((spatial_smooth hg a 1).differentiable one_ne_zero x)]
    rfl

theorem add (hf : SpatialLpJets p s f) (hg : SpatialLpJets p s g) :
    SpatialLpJets p s (fun x => f x + g x) := by
  refine ⟨fun n => (hf.smooth n).add (hg.smooth n), fun a ha => ?_⟩
  rw [add_spatial hf.smooth hg.smooth]
  exact (hf.mem a ha).add (hg.mem a ha)

theorem sub (hf : SpatialLpJets p s f) (hg : SpatialLpJets p s g) :
    SpatialLpJets p s (fun x => f x - g x) := by
  refine ⟨fun n => (hf.smooth n).sub (hg.smooth n), fun a ha => ?_⟩
  rw [sub_spatial hf.smooth hg.smooth]
  exact (hf.mem a ha).sub (hg.mem a ha)

theorem zero (p : ℝ≥0∞) (s : ℕ) : SpatialLpJets p s (fun _ => 0) := by
  refine ⟨fun _ => contDiff_const, fun a _ => ?_⟩
  change MemLp (spatialDerivative 0 a) p volume
  rw [spatialDerivative_zero]
  exact MemLp.zero

theorem constant (s : ℕ) (r : ℝ) : SpatialLpJets ∞ s (fun _ => r) := by
  have hv : MemLp (fun _ : Space3 => r) ∞ volume :=
    memLp_top_of_bound aestronglyMeasurable_const ‖r‖ (Eventually.of_forall fun _ => le_rfl)
  cases s with
  | zero =>
    refine ⟨fun _ => contDiff_const, fun a ha => ?_⟩
    have e : a = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp ha)
    subst a
    exact hv
  | succ s =>
    apply of_value_diff (fun _ => contDiff_const) hv
    intro i
    rw [show partialD (fun _ : Space3 => r) i = 0 by funext x; simp [partialD]]
    exact zero ∞ s

theorem sum {ι : Type*} {u : ι → Function3} (I : Finset ι)
    (h : ∀ i ∈ I, SpatialLpJets p s (u i)) : SpatialLpJets p s (fun x => ∑ i ∈ I, u i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero p s
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mulLeft (hf : SpatialLpJets ∞ s f) (hg : SpatialLpJets p s g) :
    SpatialLpJets p s (fun x => f x * g x) := by
  refine ⟨fun n => (hf.smooth n).mul (hg.smooth n), fun a ha => ?_⟩
  rw [spatial_product hf.smooth hg.smooth]
  simp_rw [sum_map_eq_finset]
  apply memLp_finsetSum
  intro k _
  obtain ⟨h₁, h₂, _⟩ := productLists_spec (List.getElem_mem (l := productLists a) k.isLt)
  exact (hf.mem _ (h₁.length_le.trans ha)).fun_mul (hg.mem _ (h₂.length_le.trans ha))

theorem mulRight (hf : SpatialLpJets p s f) (hg : SpatialLpJets ∞ s g) :
    SpatialLpJets p s (fun x => f x * g x) := by
  simpa only [mul_comm] using hg.mulLeft hf

theorem scale (hf : SpatialLpJets p s f) (r : ℝ) : SpatialLpJets p s (fun x => r * f x) :=
  (constant s r).mulLeft hf

theorem divConst (hf : SpatialLpJets p s f) (r : ℝ) : SpatialLpJets p s (fun x => f x / r) := by
  simpa only [div_eq_mul_inv] using hf.mulRight (constant s r⁻¹)

end SpatialLpJets
end QG.Scalar.Geometry
