import QG.Scalar.Integration.Splitting.RegisteredSplittingPhases

/-! Odd real spectral cutoffs preserve the signed occupied motion. -/

noncomputable section

open Set Filter
open scoped ContinuousFunctionalCalculus Topology

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Scattering
open private action_scalar from QG.Scalar.Integration.Splitting.RegisteredSplittingPhases

set_option autoImplicit false

/-- A real-linear intertwiner passes through the real CFC on the union
of the two compact real spectra. -/
private theorem intertwines_cfc {H : Hilbert} (L : H.E →L[ℝ] H.E)
    {A B : Op H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hL : ∀ v, A (L v) = L (B v)) (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ v, cfc f A (L v) = L (cfc f B v) := by
  let s := spectrum ℝ A ∪ spectrum ℝ B
  let : CompactSpace s := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact A).union (spectrum.isCompact B))
  let iA : C(spectrum ℝ A, s) := ⟨Set.inclusion subset_union_left, continuous_inclusion _⟩
  let iB : C(spectrum ℝ B, s) := ⟨Set.inclusion subset_union_right, continuous_inclusion _⟩
  let FA : C(s, ℝ) →⋆ₐ[ℝ] Op H :=
    (cfcHom hA).comp (ContinuousMap.compStarAlgHom' ℝ ℝ iA)
  let FB : C(s, ℝ) →⋆ₐ[ℝ] Op H :=
    (cfcHom hB).comp (ContinuousMap.compStarAlgHom' ℝ ℝ iB)
  let P (g : C(s, ℝ)) : Prop := ∀ v, FA g (L v) = L (FB g v)
  have hFA : Continuous FA := (cfcHom_continuous hA).comp (ContinuousMap.continuous_precomp iA)
  have hFB : Continuous FB := (cfcHom_continuous hB).comp (ContinuousMap.continuous_precomp iB)
  have hclosed : IsClosed {g | P g} := by
    have he : {g | P g} = ⋂ v : H.E, {g | FA g (L v) = L (FB g v)} := by
      ext g
      simp [P]
    rw [he]
    exact isClosed_iInter fun v => isClosed_eq
      ((ContinuousLinearMap.apply ℂ H.E (L v)).continuous.comp hFA)
      (L.continuous.comp ((ContinuousLinearMap.apply ℂ H.E v).continuous.comp hFB))
  have hcoord : P (ContinuousMap.restrict s (ContinuousMap.id ℝ)) := by
    intro v
    change cfcHom hA (ContinuousMap.restrict (spectrum ℝ A) (ContinuousMap.id ℝ)) (L v) =
      L (cfcHom hB (ContinuousMap.restrict (spectrum ℝ B) (ContinuousMap.id ℝ)) v)
    rw [cfcHom_id hA, cfcHom_id hB]
    exact hL v
  have hstar : star (ContinuousMap.restrict s (ContinuousMap.id ℝ)) =
      ContinuousMap.restrict s (ContinuousMap.id ℝ) := by
    ext v
    simp
  have hall (g : C(s, ℝ)) : P g := by
    refine ContinuousMap.induction_on_of_compact (p := P) ?_ hcoord
      (hstar.symm ▸ hcoord) ?_ ?_ ?_ g
    · intro r v
      change FA (algebraMap ℝ C(s, ℝ) r) (L v) = L (FB (algebraMap ℝ C(s, ℝ) r) v)
      calc
        _ = (algebraMap ℝ (Op H) r) (L v) :=
          congrArg (fun D : Op H => D (L v)) (FA.commutes r)
        _ = L ((algebraMap ℝ (Op H) r) v) := by
          simp [Algebra.algebraMap_eq_smul_one, smul_apply]
        _ = _ := congrArg (fun D : Op H => L (D v)) (FB.commutes r).symm
    · intro g₁ g₂ h₁ h₂ v
      simp only [map_add, add_apply, h₁ v, h₂ v]
    · intro g₁ g₂ h₁ h₂ v
      simp only [map_mul, mul_apply_eq_comp, h₂ v, h₁ (FB g₂ v)]
    · intro g' hg'
      have hmem : g' ∈ closure {z | P z} := mem_closure_iff_frequently.mpr hg'
      rwa [hclosed.closure_eq] at hmem
  let g : C(s, ℝ) := ⟨fun r => f r, hf.comp continuous_subtype_val⟩
  have heA : cfc f A = FA g := by rw [cfc_apply f A hA hf.continuousOn]; rfl
  have heB : cfc f B = FB g := by rw [cfc_apply f B hB hf.continuousOn]; rfl
  rw [heA, heB]
  exact hall g

/-- A continuous odd real function of the self-adjoint anchor inherits
the commutation of its imaginary multiple with the registered motion. -/
theorem anchor_odd_motion {c : Constants} {x : Realized c} (M : RadialMotion)
    (T : Op x.H) (hT : IsSelfAdjoint T)
    (hM : Function.Commute (Complex.I • T : Op x.H) (M.act x))
    (f : ℝ → ℝ) (hf : Continuous f) (ho : Function.Odd f) :
    Function.Commute (Complex.I • cfc f T : Op x.H) (M.act x) := by
  let L := (M.realAction x).toLinearIsometry.toContinuousLinearMap
  have hL (v : x.H.E) : L v = M.act x v := M.realAction_apply x v
  have hscalar : M.scalar Complex.I = Complex.I ∨ M.scalar Complex.I = -Complex.I := by
    cases M <;> simp [RadialMotion.scalar, Complex.conj_I]
  have hanchor (v : x.H.E) : Complex.I • T (M.act x v) =
      M.scalar Complex.I • M.act x (T v) := by
    simpa only [smul_apply, action_scalar] using hM v
  rcases hscalar with hs | hs
  · have h (v : x.H.E) : T (L v) = L (T v) := by
      apply smul_right_injective x.H.E Complex.I_ne_zero
      simpa only [hL, hs] using hanchor v
    intro v
    simp only [smul_apply, action_scalar, hs]
    exact congrArg (Complex.I • ·) (by simpa only [hL] using intertwines_cfc L hT hT h f hf v)
  · have h (v : x.H.E) : (-T) (L v) = L (T v) := by
      apply smul_right_injective x.H.E Complex.I_ne_zero
      have hv := hanchor v
      rw [hs, neg_smul] at hv
      simp only [neg_apply, hL, smul_neg, hv, neg_neg]
    have hfun : (fun r : ℝ => f (-r)) = fun r => -f r := funext ho
    have hodd : cfc f (-T) = -cfc f T := by
      calc
        cfc f (-T) = cfc (fun r => f (-r)) T := by
          simpa only [neg_one_smul, neg_one_mul] using
            (cfc_comp_const_mul (-1 : ℝ) f T hf.continuousOn hT).symm
        _ = -cfc f T := by rw [hfun, cfc_neg]
    intro v
    simp only [smul_apply, action_scalar, hs, neg_smul]
    have hv := intertwines_cfc L hT.neg hT h f hf v
    rw [hodd, neg_apply, hL, hL] at hv
    rw [neg_eq_iff_eq_neg.mp hv, smul_neg]

end QG.Scalar.Fields.OccupiedSandwich
