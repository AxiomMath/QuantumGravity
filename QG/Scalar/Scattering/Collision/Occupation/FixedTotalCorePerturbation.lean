import QG.Scalar.Scattering.Collision.Generators.FixedTotalGroupComparison
import QG.Scalar.Scattering.Collision.Occupation.CollisionBoundedPerturbation
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import Mathlib.Analysis.Normed.Operator.Extend

/-! A bounded difference of the full pairings on a common graph core controls
the signed groups. This uses the full core of each generator, including
number-changing blocks. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Recognition QG.Spectral

variable {H : Hilbert}

/-- A bound on the difference tested on a dense common graph core gives the
bounded generator difference and the resulting signed group estimate. -/
theorem fullFibreGroup_sub_le_of_common_core
    {S T : Spectrum H} (G G' : BoundedInteraction.Group H)
    (hG : Stone S G.U) (hG' : Stone T G'.U)
    (D : Submodule ℂ H.E) (hd : Dense (D : Set H.E))
    (hDS : D ≤ S.operator.domain) (hDT : D ≤ T.operator.domain)
    (hS : IsGraphCore S.operator D) (hT : IsGraphCore T.operator D)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ u v : D,
      ‖⟪(v : H.E), T.operator ⟨u, hDT u.property⟩ -
        S.operator ⟨u, hDS u.property⟩⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖) :
    ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧
      (∀ v w, Graph T.operator v w ↔ Graph S.operator v (w - B v)) ∧
      (∀ t v, ‖G'.U t v - G.U t v‖ ≤ |t| * C * ‖v‖) := by
  let L : D →ₗ[ℂ] H.E :=
    T.operator.toFun.comp (Submodule.inclusion hDT) -
      S.operator.toFun.comp (Submodule.inclusion hDS)
  have hL (u : D) : ‖L u‖ ≤ C * ‖u‖ := by
    have htest (v : H.E) : ‖⟪v,L u⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖ := by
      apply closure_minimal (t := {v : H.E | ‖⟪v,L u⟫_ℂ‖ ≤ C * ‖u‖ * ‖v‖})
        (fun w hw => hbound u ⟨w,hw⟩) (isClosed_le (by fun_prop) (by fun_prop)) (hd v)
    have hh := htest (L u)
    have hself : ‖⟪L u,L u⟫_ℂ‖ = ‖L u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      change ‖Complex.ofReal ‖L u‖‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hself] at hh
    by_cases hp : 0 < ‖L u‖
    · exact le_of_mul_le_mul_right (by simpa only [pow_two, mul_assoc] using hh) hp
    · exact (le_of_not_gt hp).trans (mul_nonneg hC (norm_nonneg _))
  let B : Op H := L.extendOfNorm D.subtype
  have hd' : DenseRange (D.subtype : D → H.E) := hd.denseRange_val
  have hB (u : D) : B u = L u := LinearMap.extendOfNorm_eq hd' ⟨C, hL⟩ u
  have hnorm : ‖B‖ ≤ C := B.opNorm_le_bound hC (LinearMap.norm_extendOfNorm_apply_le hd' C hL)
  have hBsa : IsSelfAdjoint B := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    apply DFunLike.coe_injective
    apply Continuous.ext_on hd B.adjoint.continuous B.continuous
    intro u hu
    let uD : D := ⟨u,hu⟩
    apply hd'.eq_of_inner_right ℂ
    intro v
    change ⟪(v : H.E), B.adjoint (uD : H.E)⟫_ℂ = ⟪(v : H.E), B (uD : H.E)⟫_ℂ
    rw [B.adjoint_inner_right, hB v, hB uD]
    change ⟪T.operator ⟨v, hDT v.property⟩ - S.operator ⟨v, hDS v.property⟩, (uD : H.E)⟫_ℂ =
      ⟪(v : H.E), T.operator ⟨uD, hDT uD.property⟩ - S.operator ⟨uD, hDS uD.property⟩⟫_ℂ
    have ht : ⟪T.operator ⟨v, hDT v.property⟩, (uD : H.E)⟫_ℂ =
        ⟪(v : H.E), T.operator ⟨uD, hDT uD.property⟩⟫_ℂ :=
      (realSymmetric T measurable_id ⟨(v : H.E), hDT v.property⟩
        ⟨(uD : H.E), hDT uD.property⟩)
    have hs : ⟪S.operator ⟨v, hDS v.property⟩, (uD : H.E)⟫_ℂ =
        ⟪(v : H.E), S.operator ⟨uD, hDS uD.property⟩⟫_ℂ :=
      (realSymmetric S measurable_id ⟨(v : H.E), hDS v.property⟩
        ⟨(uD : H.E), hDS uD.property⟩)
    rw [inner_sub_left, inner_sub_right, ht, hs]
  have hgraph : ∀ v w, Graph T.operator v w ↔ Graph S.operator v (w - B v) := by
    intro v w
    rw [← addBoundedCollision_graph, hT, addBoundedCollision_graphCore B hS]
    have hset : {p : H.E × H.E | p.1 ∈ (D : Set H.E) ∧ Graph T.operator p.1 p.2} =
        {p : H.E × H.E | p.1 ∈ (D : Set H.E) ∧ Graph (addBoundedCollision S.operator B) p.1 p.2} := by
      ext ⟨u,y⟩
      simp only [mem_ofPred_eq]
      refine and_congr_right fun hu => ?_
      let uD : D := ⟨u,hu⟩
      have hSu : Graph S.operator u (S.operator ⟨u,hDS hu⟩) := ⟨hDS hu,rfl⟩
      have hTu : Graph T.operator u (T.operator ⟨u,hDT hu⟩) := ⟨hDT hu,rfl⟩
      rw [addBoundedCollision_graph]
      change Graph T.operator u y ↔ Graph S.operator u (y - B uD)
      rw [hB uD]
      have he : L uD = T.operator ⟨u,hDT hu⟩ - S.operator ⟨u,hDS hu⟩ := rfl
      rw [he]
      constructor
      · intro ht
        have hy := (graphValue ht (hDT hu)).symm.trans (graphValue hTu (hDT hu))
        rw [hy, sub_sub_cancel]
        exact hSu
      · intro hs
        have heq := (graphValue hs (hDS hu)).symm.trans (graphValue hSu (hDS hu))
        have hy : y = T.operator ⟨u,hDT hu⟩ := by
          calc
            y = (y - (T.operator ⟨u,hDT hu⟩ - S.operator ⟨u,hDS hu⟩)) +
                (T.operator ⟨u,hDT hu⟩ - S.operator ⟨u,hDS hu⟩) := (sub_add_cancel _ _).symm
            _ = _ := by rw [heq]; abel
        exact hy ▸ hTu
    rw [hset]
  obtain ⟨R,hR,hRgraph⟩ := G.exists_perturbedSpectrum hG hBsa
  have he (t : ℝ) (v : H.E) : (G.perturb B hBsa).U t v = G'.U t v := by
    simpa only [one_mul, one_smul, one_apply_eq_self] using
      stone_group_intertwines hR hG' (1 : Op H) 1
        (fun v w h => by
          simpa only [one_smul, one_apply_eq_self] using
            (hgraph v w).2 ((hRgraph v w).1 h)) t v
  refine ⟨B, hBsa, hnorm, hgraph, fun t v => ?_⟩
  rw [← he t v, BoundedInteraction.Group.perturb_apply]
  exact (norm_perturbedFibreOrbit_sub_le G hBsa t v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)) (norm_nonneg _))

end QG.Scalar.Scattering
