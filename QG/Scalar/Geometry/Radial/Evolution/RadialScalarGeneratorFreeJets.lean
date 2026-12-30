import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource

/-! Background higher free derivatives hit by differentiated scalar
principal coefficients. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private compact_profile_spatial_decay profile_smooth bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private radial_word_add radial_word_scale from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumSourcePrice

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {N : ι → ℝ}

theorem CoefficientRay.base_frozen {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay N f) : CoefficientRay N (fun a _ => f a 0) := by
  obtain ⟨B,hB,_,h⟩ := hf
  exact CoefficientRay.frozen hN ⟨B,hB,fun a => ⟨(h a).2.1,(h a).2.2.1⟩⟩

theorem CoefficientRay.sub_base_mul {f g : ScalarRay ι} (hN : ∀ a, 0 ≤ N a)
    (hf : CoefficientRay N f) (hg : BaseRate g)
    (hd : ∀ a x, DifferentiableAt ℝ (fun s => g a s x) 0) :
    RateRay N (fun a s x => (f a s x - f a 0 x) * g a s x) := by
  exact (hf.sub (hf.base_frozen hN)).zero_mul_frozen hN (fun _ _ => sub_self _) hd hg

namespace SelectedScalarDirection
variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

theorem free_velocity_word (r : SelectedScalarDirection A K C) (j : Component) (l : List Axis)
    (x : Space3) : HasDerivAt (fun s => spatialDerivative (velocity (r.free s) j) l x)
      (spatialDerivative (velocity r.w j) l x) 0 := by
  have h₁ := velocity_smooth_order (A.lift r.t).2.1 j
  have h₂ := velocity_smooth_order r.hw j
  have he (s : ℝ) : spatialDerivative (velocity (r.free s) j) l =
      spatialDerivative (velocity (A.y r.t) j) l + s • spatialDerivative (velocity r.w j) l := by
    have hs : ∀ n : ℕ, ContDiff ℝ n (s • velocity r.w j) := fun n => (h₂ n).const_smul s
    rw [free, (massRay_freeField_affine ((A.lift r.t).2.1 2) (r.hw 2) s).2 j,
      radial_word_add h₁ hs, radial_word_scale]
  simp_rw [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' 0).mul_const (spatialDerivative (velocity r.w j) l x)).const_add
      (spatialDerivative (velocity (A.y r.t) j) l x)

private theorem scalar_profile_gradient_base (hK : IsCompact K) (q : Option Axis) (k : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s => partialD (sliceProfile (r.free s) q) k) := by
  choose D hD hDecay using fun n => compact_profile_spatial_decay A hK n
  obtain ⟨E,hE,hNorm⟩ := continuation_compact_xNorm_bound A hK 7
  let B := ∑ n ∈ Finset.range 8, D n
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hD n
  refine ⟨max B (2*E), hB.trans (le_max_left _ _), fun r => ?_⟩
  dsimp only
  rw [r.free_zero]
  have hy := (A.lift r.t).2.1
  have hs (n : ℕ) : ContDiff ℝ n (partialD (sliceProfile (A.y r.t) q) k) :=
    partialD_smooth ((profile_smooth hy q).of_le (by simp)) k
  refine ⟨⟨hs,fun l hl x => ?_⟩, ⟨hs,fun l hl => ?_⟩⟩
  · have hn : (l ++ [k]).length < 8 := by simp only [List.length_append, List.length_singleton]; omega
    have he : spatialDerivative (partialD (sliceProfile (A.y r.t) q) k) l =
        spatialDerivative (sliceProfile (A.y r.t) q) (l ++ [k]) := by
      simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [he, Real.norm_eq_abs]
    have hh := hDecay (l ++ [k]).length r.t r.ht q (l ++ [k]) rfl x
    have hw : 1 ≤ ScalarModel.bracket x ^ (4 + (l ++ [k]).length) := one_le_pow₀ (bracket_ge_one x)
    refine hh.trans ((div_le_self (hD _) hw).trans (?_ : D (l ++ [k]).length ≤ max B (2*E)))
    exact (Finset.single_le_sum (fun n _ => hD n) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · have hV := radial_velocity_word_l2 (m := 7) (l ++ [k])
      (by simp only [List.length_append, List.length_singleton]; omega) hy sc
    have hP (j : Axis) := radial_position_word_l2 (m := 7) (l ++ [k,j]) (by simp)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hy sc
    have hBound := mul_le_mul_of_nonneg_left (hNorm r.t r.ht) (by norm_num : (0 : ℝ) ≤ 2)
    cases q with
    | none =>
      refine ⟨?_,?_⟩
      · simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using hV.1
      · simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
          hV.2.trans (hBound.trans (le_max_right _ _))
    | some j =>
      refine ⟨?_,?_⟩
      · simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using (hP j).1
      · simpa only [sliceProfile, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using
          (hP j).2.trans (hBound.trans (le_max_right _ _))

theorem scalar_velocity_gradient_base (hK : IsCompact K) (k : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s => partialD (velocity (r.free s) sc) k) :=
  scalar_profile_gradient_base hK none k

theorem scalar_position_hessian_base (hK : IsCompact K) (k j : Axis) :
    BaseRate (fun (r : SelectedScalarDirection A K C) s =>
      partialD (partialD (position (r.free s) sc) j) k) :=
  scalar_profile_gradient_base hK (some j) k

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
