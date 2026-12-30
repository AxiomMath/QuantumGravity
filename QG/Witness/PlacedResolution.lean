import QG.Recognition.Operators

/-! Spectral transport from varying oscillator Hilbert spaces
to one fixed carrier, at every measurable set. -/

noncomputable section
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X : Type} [MeasurableSpace X]

/-- Put the actual PVM in new coordinates and use the maximal calculus. -/
def placedPVM (U : Unitary K H) (A : ScalarModel.Spectral K X) : PVM H X where
  P s := carry U (A.P s)
  unit := by
    ext v
    rw [carryApply, A.unit, one_apply_eq_self, U.apply_symm_apply, one_apply_eq_self]
  symm s hs := by
    have h := A.symm s hs
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h ⊢
    rw [← carryAdj, h]
  inter s t hs ht := by
    rw [A.inter s t hs ht]
    exact ContinuousLinearMap.ext (carryMul U _ _)
  add s hs hd v := by
    simp only [carryApply]
    exact (A.add s hs hd (U.symm v)).map U U.continuous
  law v := A.law (U.symm v)
  finite v := A.finite _
  mass v s hs := by rw [A.mass _ _ hs, carryApply, U.norm_map]

theorem placedLaw (U : Unitary K H) (A : ScalarModel.Spectral K X) (v : K.E) :
    (placedPVM U A).spectral.law (U v) = A.law v := by
  change A.law (U.symm (U v)) = A.law v
  rw [U.symm_apply_apply]

theorem placedBounded (U : Unitary K H) (A : ScalarModel.Spectral K X)
    {f : X → ℂ} (hf : IsBoundedBorel f) :
    (placedPVM U A).spectral.bounded f = carry U (A.bounded f) := by
  ext v
  obtain ⟨x,rfl⟩ := U.surjective v
  rw [transferBounded (placedLaw U A) hf, carryAt]

end QG.Witness
