import QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

/-! Exact auxiliary derivative of the order-six residual. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction ENNReal

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.ScalarModel.BH

open private dense_includeCompactWeak includeCompactWeak from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private dense_strongCompactSlots from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing

@[reducible] private local instance strongKernelPartialWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance strongKernelPartialWeakInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

set_option synthInstance.maxSize 2048
private theorem auxiliaryLine_hasDerivAt {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : ℝ × E → G} {p : E} (hF : DifferentiableAt ℝ F (0,p))
    (d : E) (L : G →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ => L (F (0,p+s • d))) (L (fderiv ℝ F (0,p) (0,d))) 0 := by
  have hline : HasDerivAt (fun s : ℝ => ((0 : ℝ), p + s • d)) (0,d) 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p
    simpa only [one_smul] using (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hd
  have hd : HasDerivAt (fun s : ℝ => F (0,p+s • d)) (fderiv ℝ F (0,p) (0,d)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact L.hasFDerivAt.comp_hasDerivAt 0 hd

set_option maxHeartbeats 1100000 in
/-- Exact partial derivative identification for the strong residual.
It suffices to identify the physical weak pairings on compact auxiliary
lines near the actual entrance. Density extends the identity to all
order-six directions and all weak test vectors. -/
theorem continuation_strongResidual_partialDerivative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (F : ℝ × (AuxiliarySlot → ScalarCompletion 6) → AuxiliarySlot → ScalarCompletion 6)
    (p : AuxiliarySlot → ScalarCompletion 6) (hF : DifferentiableAt ℝ F (0,p))
    (hpair : ∀ v w : TestAux, compactAux v → compactAux w →
      let d := fun q => includeScalar 6 (testSlot q v)
      ∀ᶠ s in 𝓝 (0 : ℝ),
        ⟪strongAuxiliaryForget (F (0,p+s • d)), includeWeakAux w⟫_ℝ =
          weakVariation units (A.y t) (A.a t + s • testAux v) (testAux w)) :
    ∀ u : AuxiliarySlot → ScalarCompletion 6,
      strongAuxiliaryForget ((fderiv ℝ F (0,p) ∘L ContinuousLinearMap.inr ℝ ℝ _) u) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u) := by
  obtain ⟨_,hy,_,_,_,ha,_⟩ := A.lift t
  let T := (strongAuxiliaryForget.comp (fderiv ℝ F (0,p))).comp
    (ContinuousLinearMap.inr ℝ ℝ (AuxiliarySlot → ScalarCompletion 6))
  let S := (weakHessianOperator (continuationCentreHessianCoefficients A t)).comp strongAuxiliaryForget
  intro u
  change T u = S u
  refine dense_strongCompactSlots.induction_on u (isClosed_eq T.continuous S.continuous) ?_
  intro v
  apply ext_inner_right ℝ
  intro w
  refine dense_includeCompactWeak.induction_on w
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro w
  let d := fun q => includeScalar 6 (testSlot q v.val)
  change ⟪T d, includeWeakAux w.val⟫_ℝ = ⟪S d, includeWeakAux w.val⟫_ℝ
  let w₀ := includeWeakAux w.val
  let L : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] ℝ :=
    (innerSL ℝ w₀).comp strongAuxiliaryForget
  have hd : HasDerivAt (fun s : ℝ => ⟪strongAuxiliaryForget (F (0,p+s • d)), w₀⟫_ℝ)
      ⟪T d, w₀⟫_ℝ 0 := by
    have hh := auxiliaryLine_hasDerivAt (E := AuxiliarySlot → ScalarCompletion 6)
      (G := AuxiliarySlot → ScalarCompletion 6) hF d L
    change HasDerivAt (fun s : ℝ => ⟪w₀, strongAuxiliaryForget (F (0,p+s • d))⟫_ℝ)
      ⟪w₀, T d⟫_ℝ 0 at hh
    simp_rw [← real_inner_comm w₀] at hh
    exact hh
  have hd' := weakVariation_hasDerivAt_auxiliary (Energy.regularPoint_of_stationary ha hy) hy
    (fun f hf => (ha.regular f hf).1 2) (fun f hf => (v.property f hf).2 2) w.property
  have hp : (fun s : ℝ => ⟪strongAuxiliaryForget (F (0,p+s • d)), w₀⟫_ℝ) =ᶠ[𝓝 0]
      (fun s => weakVariation units (A.y t) (A.a t + s • testAux v.val) (testAux w.val)) :=
    hpair v.val w.val v.property w.property
  have hn : ⟪T d, w₀⟫_ℝ =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel units (A.y t) (A.a t))
        (testAux v.val) (testAux w.val) x :=
    (hd.congr_of_eventuallyEq hp.symm).unique hd'
  have hforget : strongAuxiliaryForget d = includeWeakAux v.val := by
    apply PiLp.ext
    intro i
    exact dirichletForget_test (by decide) _
  have hKernel := weakHessianOperator_apply_compact (continuationCentreHessianCoefficients A t)
    v.val w.val v.property w.property
  have he : (∫ x, auxiliaryKernelDensity (continuationCentreHessianCoefficients A t).kernel
      (testAux v.val) (testAux w.val) x) =
      ∫ x, auxiliaryKernelDensity (canonicalHessianKernel units (A.y t) (A.a t))
        (testAux v.val) (testAux w.val) x := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (continuationCentreHessianCoefficients_ae A t i)]
      with x hx
    simp only [auxiliaryKernelDensity, hx]
  change ⟪T d, w₀⟫_ℝ = ⟪weakHessianOperator (continuationCentreHessianCoefficients A t)
    (strongAuxiliaryForget d), includeWeakAux w.val⟫_ℝ
  rw [hforget, hKernel, he]
  exact hn

end QG.Scalar.Geometry.Dirichlet
