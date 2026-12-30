import QG.Canonical.Scattering

/-! Local rectification of the four conservation equations with Jacobian one
at the centre. The ambient norm and Haar measure stay in the original coordinates. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem split_derivative (D : E →L[ℝ] Four) (hd : Function.Surjective D) :
    ∃ L : E ≃L[ℝ] Four × LinearMap.ker D.toLinearMap, ∀ y, (L y).1 = D y := by
  obtain ⟨p, h⟩ := Submodule.exists_isCompl D.ker
  let e := LinearMap.equivProdOfSurjectiveOfIsCompl D.toLinearMap
    (D.ker.projectionOnto p h) (LinearMap.range_eq_top.mpr hd)
    (Submodule.range_projectionOnto h) (by rw [Submodule.ker_projectionOnto]; exact h)
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl⟩

theorem conservation_chart (f : E → Four) (x : E) (hc : ContDiffAt ℝ 1 f x)
    (hs : Function.Surjective (fderiv ℝ f x)) :
    ∃ (L : E ≃L[ℝ] Four × (fderiv ℝ f x).ker) (e : OpenPartialHomeomorph E E),
      x ∈ e.target ∧ (∀ y ∈ e.source, f (e y) = (L y).1) ∧
      (∀ y ∈ e.source, ContDiffAt ℝ 1 e y) ∧
      fderiv ℝ e (e.symm x) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨L, hL⟩ := split_derivative _ hs
  let g := fun y => (f y, (L y).2)
  let ψ := fun y => L.symm (g y)
  have hg : HasFDerivAt g L.toContinuousLinearMap x := by
    have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.prodMk (L.hasFDerivAt.snd (x := x))
    have he : L.toContinuousLinearMap = (fderiv ℝ f x).prod ((ContinuousLinearMap.snd ℝ Four (fderiv ℝ f x).ker |>.comp L.toContinuousLinearMap)) := by
      apply ContinuousLinearMap.ext
      intro y
      exact Prod.ext (hL y) rfl
    rw [he]
    exact hd
  let I := ContinuousLinearEquiv.refl ℝ E
  have hd : HasFDerivAt ψ (I : E →L[ℝ] E) x := by
    have h := L.symm.hasFDerivAt.comp x hg
    have he : (L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap) = (I : E →L[ℝ] E) :=
      ContinuousLinearMap.ext fun y => L.symm_apply_apply y
    rw [he] at h
    exact h
  have hψ : ContDiffAt ℝ 1 ψ x := L.symm.contDiff.contDiffAt.comp x
    (hc.prodMk (L.contDiff.contDiffAt.snd))
  let a := hψ.toOpenPartialHomeomorph ψ hd one_ne_zero
  have hx : x ∈ a.source := hψ.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hi : ContDiffAt ℝ 1 a.symm (a x) := hψ.to_localInverse hd one_ne_zero
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp (hi.eventually (by simp))
  refine ⟨L, a.symm.restrOpen U ho, ⟨hx, hu⟩, ?_, fun y hy => hU hy.2, ?_⟩
  · intro y hy
    have he : ψ (a.symm y) = y := a.right_inv hy.1
    have := congrArg (fun p => (L p).1) he
    change f (a.symm y) = _
    simpa only [ψ, L.apply_symm_apply, g] using this
  · have h : HasFDerivAt a (I : E →L[ℝ] E) (a.symm (a x)) := by
      rw [a.left_inv hx]
      exact hd
    exact (a.hasFDerivAt_symm (a.map_source hx) h).fderiv

end QG.Scalar.Scattering
