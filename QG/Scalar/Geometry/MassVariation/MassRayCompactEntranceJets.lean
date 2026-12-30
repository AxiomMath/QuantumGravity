import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual

/-! Uniform auxiliary value and positive-order rate norms on compact
sets of actual continuation dates. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private spatialDerivative_append_word from QG.Scalar.Geometry.MassVariation.MassRayEntranceSpatialJets
open private lpNorm_three_le_of_two_and_six from QG.Scalar.Geometry.Dirichlet.AuxSobolev

/-- All fixed finite orders of the actual auxiliary fields have one
physical sup and L⁶ bound on compact date sets. Positive-order fields
also have the uniform L² and L³ bounds used by the rate products. -/
theorem continuation_centre_auxiliary_spatialDerivative_norms_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ N →
      let f := spatialDerivative (auxiliarySlot (A.a t) q) l
      (∀ x, ‖f x‖ ≤ C) ∧ (MemLp f 6 volume ∧ lpNorm f 6 volume ≤ C) ∧
        (0 < l.length → (MemLp f 2 volume ∧ lpNorm f 2 volume ≤ C) ∧
          MemLp f 3 volume ∧ lpNorm f 3 volume ≤ C) := by
  obtain ⟨B,hB,hL2⟩ := continuation_centre_auxiliary_spatialDerivative_bound_on_compact A hK (N+3)
  let R := max 0 compactSobolevConstant * (Fintype.card Axis : ℝ) * B
  have hR : 0 ≤ R := by positivity
  let S := ‖dirichletValue 0‖ * ((Fintype.card (Orders 2) : ℝ) *
    (Fintype.card (Axis × Axis) : ℝ) * B)
  have hS : 0 ≤ S := by positivity
  refine ⟨max S (max B R), hS.trans (le_max_left _ _),fun t ht q l hl => ?_⟩
  let f := spatialDerivative (auxiliarySlot (A.a t) q) l
  obtain ⟨_,_,_,_,_,hstat,_⟩ := A.lift t
  have hf (n : ℕ) : ContDiff ℝ n f := spatial_smooth (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 l n
  have hbound (w : List Axis) (hw : 0 < w.length) (hlen : w.length ≤ 3) :
      MemLp (spatialDerivative f w) 2 volume ∧ lpNorm (spatialDerivative f w) 2 volume ≤ B := by
    dsimp only [f]
    rw [spatialDerivative_append_word]
    exact hL2 t ht q (w++l) (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
  have hsome : MemLp f 2 volume ∨ MemLp f 6 volume := by
    rcases l with _ | ⟨i,k⟩
    · exact Or.inr (hstat.dirichlet _ (auxiliarySlot_mem (A.a t) q))
    · exact Or.inl (hL2 t ht q (i::k) (by simp) (by simp only [List.length_cons] at hl ⊢; omega)).1
  have h6 := sobolev_l6_of_memLp (hf 1) (fun i => (hbound [i] (by simp) (by simp)).1) hsome
  have hsum : ∑ i : Axis, lpNorm (partialD f i) 2 volume ≤ (Fintype.card Axis : ℝ) * B := by
    calc
      _ ≤ ∑ _i : Axis, B := Finset.sum_le_sum (fun i _ => (hbound [i] (by simp) (by simp)).2)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h6B : lpNorm f 6 volume ≤ R := h6.2.trans (by
    dsimp only [R]
    rw [mul_assoc]
    exact mul_le_mul (le_max_right _ _) hsum (Finset.sum_nonneg (fun _ _ => lpNorm_nonneg)) (le_max_left _ _))
  obtain ⟨v,hv,heq⟩ := exists_dirichletValue_of_spatial_jets 0 f hf h6.1 hB hbound
  refine ⟨fun x => ?_,⟨h6.1,h6B.trans ((le_max_right B R).trans (le_max_right _ _))⟩,fun hl' => ?_⟩
  · change ‖f x‖ ≤ _
    rw [← heq x]
    exact ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
      (((dirichletValue 0).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hv (ContinuousLinearMap.opNorm_nonneg _)))).trans (le_max_left _ _)
  · have h2 := hL2 t ht q l hl' (by omega)
    have h3 := lpNorm_three_le_of_two_and_six h2.1 h6.1
    exact ⟨⟨h2.1,h2.2.trans ((le_max_left B R).trans (le_max_right _ _))⟩,
      h3.1,(h3.2.trans (max_le_max h2.2 h6B)).trans (le_max_right _ _)⟩

end QG.Scalar.Geometry.Dirichlet
