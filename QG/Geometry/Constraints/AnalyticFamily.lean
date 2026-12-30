import QG.Geometry.Constraints.AnalyticSolve

/-! Analytic families of invertible operators obtained by differentiating in one variable. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Geometry

/-- The derivative in the second variable has an analytic inverse near the flat operator.
If the evaluations are homogeneous in that variable, the derivative recovers all of them
on one parameter neighborhood. -/
theorem analytic_family {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {I : Type*}
    (eval : I → Y →L[ℝ] ℝ) (A : X ≃L[ℝ] Y)
    {F : E × X → Y} (ha : AnalyticAt ℝ F 0)
    (hflat : ∀ᶠ x in 𝓝 0, F (0, x) = A x)
    (G : E → X → I → ℝ)
    (hG : ∀ᶠ p : E × X in 𝓝 0, ∀ i, eval i (F p) = G p.1 p.2 i)
    (hscale : ∀ᶠ z in 𝓝 0, ∀ x (t : ℝ) i, G z (t • x) i = t * G z x i) :
    ∃ M : E → X ≃L[ℝ] Y, M 0 = A ∧
      AnalyticAt ℝ (fun z => (M z).toContinuousLinearMap) 0 ∧
      AnalyticAt ℝ (fun z => (M z).symm.toContinuousLinearMap) 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 0,
        ‖(M z).symm.toContinuousLinearMap‖ ≤ C ∧ ∀ x i, eval i (M z x) = G z x i := by
  classical
  let inl : E →L[ℝ] E × X := ContinuousLinearMap.inl ℝ E X
  let inr : X →L[ℝ] E × X := ContinuousLinearMap.inr ℝ E X
  let B (z : E) : X →L[ℝ] Y := fderiv ℝ F (inl z) ∘L inr
  have hB0 : B 0 = A.toContinuousLinearMap := by
    dsimp only [B]
    rw [map_zero]
    have h := ha.differentiableAt.hasFDerivAt
    have he : HasFDerivAt F (fderiv ℝ F 0) (inr 0) := by rwa [map_zero]
    exact (he.comp 0 inr.hasFDerivAt).unique
      (A.hasFDerivAt.congr_of_eventuallyEq hflat)
  have hB : AnalyticAt ℝ B 0 := by
    have hdF := ha.fderiv.comp_of_eq (inl.analyticAt 0) (map_zero inl)
    exact ((ContinuousLinearMap.compL ℝ X (E × X) Y).analyticAt_bilinear _).comp
      (hdF.prod (analyticAt_const (v := inr)))
  let N (z : E) : X →L[ℝ] X := A.symm.toContinuousLinearMap ∘L B z
  have hN0 : N 0 = 1 := by
    ext x
    simp [N, hB0]
  have hN : AnalyticAt ℝ N 0 :=
    ((ContinuousLinearMap.compL ℝ X Y X A.symm.toContinuousLinearMap).analyticAt _).comp hB
  have hUnit0 : IsUnit (N 0) := by rw [hN0]; exact isUnit_one
  have hUnitNhd : {L : X →L[ℝ] X | IsUnit L} ∈ 𝓝 (N 0) := Units.isOpen.mem_nhds hUnit0
  have hUnits : ∀ᶠ z in 𝓝 0, IsUnit (N z) := hN.continuousAt.tendsto hUnitNhd
  have hInvN : AnalyticAt ℝ (fun z => Ring.inverse (N z)) 0 :=
    (analyticAt_inverse (𝕜 := ℝ) (A := X →L[ℝ] X) hUnit0.unit).comp_of_eq
      hN hUnit0.unit_spec.symm
  let invB (z : E) : Y →L[ℝ] X := Ring.inverse (N z) ∘L A.symm.toContinuousLinearMap
  have hInvB : AnalyticAt ℝ invB 0 :=
    ((ContinuousLinearMap.compL ℝ Y X X).analyticAt_bilinear _).comp
      (hInvN.prod analyticAt_const)
  let M (z : E) : X ≃L[ℝ] Y :=
    if h : IsUnit (N z) then (ContinuousLinearEquiv.ofUnit h.unit).trans A else A
  have hForward {z : E} (hz : IsUnit (N z)) : (M z).toContinuousLinearMap = B z := by
    simp only [M, dite_eq_left hz]
    ext x
    change A ((↑hz.unit : X →L[ℝ] X) x) = B z x
    rw [IsUnit.unit_spec]
    simp [N]
  have hBackward {z : E} (hz : IsUnit (N z)) :
      (M z).symm.toContinuousLinearMap = invB z := by
    simp only [M, dite_eq_left hz]
    ext y
    change (↑hz.unit⁻¹ : X →L[ℝ] X) (A.symm y) = Ring.inverse (N z) (A.symm y)
    have he : Ring.inverse (N z) = (↑hz.unit⁻¹ : X →L[ℝ] X) :=
      (congrArg Ring.inverse hz.unit_spec).symm.trans (Ring.inverse_unit hz.unit)
    rw [he]
  have hM0 : M 0 = A := by
    ext x
    exact DFunLike.congr_fun ((hForward hUnit0).trans hB0) x
  have hMA : AnalyticAt ℝ (fun z => (M z).toContinuousLinearMap) 0 :=
    hB.congr (hUnits.mono fun _ hz => (hForward hz).symm)
  have hMI : AnalyticAt ℝ (fun z => (M z).symm.toContinuousLinearMap) 0 :=
    hInvB.congr (hUnits.mono fun _ hz => (hBackward hz).symm)
  let C := ‖A.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hC0 : ‖(M 0).symm.toContinuousLinearMap‖ < C := by
    rw [hM0]
    exact lt_add_of_pos_right _ zero_lt_one
  have hBound : ∀ᶠ z in 𝓝 0, ‖(M z).symm.toContinuousLinearMap‖ ≤ C :=
    hMI.continuousAt.norm.tendsto.eventually_le_const hC0
  have hAlong : Tendsto inl (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (inl.continuous.continuousAt (x := 0)).tendsto
  have hLocal := hAlong.eventually hG.eventually_nhds
  have hAnalytic := hAlong.eventually ha.eventually_analyticAt
  refine ⟨M, hM0, hMA, hMI, C, hC, ?_⟩
  filter_upwards [hUnits, hBound, hLocal, hAnalytic, hscale] with z hz hbound hlocal hAz hscale_z
  refine ⟨hbound, ?_⟩
  intro x i
  let ray (t : ℝ) : E × X := (z, t • x)
  have hRay0 : ray 0 = inl z := by simp [ray, inl]
  have hRay : HasDerivAt ray (inr x) 0 := by
    simpa [ray, inr] using (hasDerivAt_const (x := (0 : ℝ)) z).prodMk
      ((hasDerivAt_id' (0 : ℝ)).smul_const x)
  have hDerivF : HasDerivAt (F ∘ ray) (B z x) 0 :=
    hAz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRay hRay0.symm
  have hDerivEval : HasDerivAt (fun t => eval i (F (ray t))) (eval i (B z x)) 0 :=
    (eval i).hasFDerivAt.comp_hasDerivAt 0 hDerivF
  have hRayT : Tendsto ray (𝓝 0) (𝓝 (inl z)) := by
    rw [← hRay0]
    exact hRay.continuousAt.tendsto
  have hEq : (fun t => eval i (F (ray t))) =ᶠ[𝓝 0] (fun t => t * G z x i) :=
    (hRayT.eventually hlocal).mono fun t ht => (ht i).trans (hscale_z x t i)
  have hDerivG : HasDerivAt (fun t => t * G z x i) (G z x i) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (G z x i)
  have hEval := (hDerivEval.congr_of_eventuallyEq hEq.symm).unique hDerivG
  change eval i ((M z).toContinuousLinearMap x) = _
  rw [hForward hz]
  exact hEval

end QG.Geometry
