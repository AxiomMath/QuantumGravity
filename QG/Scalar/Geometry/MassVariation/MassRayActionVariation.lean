import QG.Scalar.Geometry.MassVariation.MassRayStrongAction

/-! Extend canonical stationarity from compact tests to the completed
auxiliary directions of the actual entrance action. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private dense_strongCompactSlots from QG.Scalar.Geometry.MassVariation.MassRayWeakHessianPairing
open private nativeAuxiliaryIncrement_test from QG.Scalar.Geometry.MassVariation.MassRayEntranceImplicit
open private nativeAuxiliaryIncrement_zero' from QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual

private abbrev StrongAux := AuxiliarySlot → ScalarCompletion 6

private theorem nativeAuxiliaryIncrement_add (v u : StrongAux) :
    nativeAuxiliaryIncrement (v + u) = nativeAuxiliaryIncrement v + nativeAuxiliaryIncrement u := by
  have h (q : AuxiliarySlot) : auxiliarySlot (nativeAuxiliaryIncrement (v + u)) q =
      auxiliarySlot (nativeAuxiliaryIncrement v) q + auxiliarySlot (nativeAuxiliaryIncrement u) q := by
    simp only [nativeAuxiliaryIncrement_slot, Pi.add_apply, map_add,
      BoundedContinuousFunction.coe_add]
  exact Prod.ext (Prod.ext (h (false,none)) (funext fun i => h (false,some i)))
    (Prod.ext (h (true,none)) (funext fun i => h (true,some i)))

/-- Whenever the full entrance action is differentiable and the
physical lift is stationary, its auxiliary partial derivative vanishes
on the entire order-six completion. -/
theorem strongRayAction_fderiv_auxiliary_eq_zero {y w : Amp} {a : Aux}
    {z : StrongRayParameter}
    (hd : DifferentiableAt ℝ (fun p : StrongRayParameter =>
      Energy.action units (y + p.1 • w) 0 (strongRayAuxiliary a p)) z)
    (hs : Energy.Stationary units (y + z.1 • w) 0 (strongRayAuxiliary a z))
    (u : AuxiliarySlot → ScalarCompletion 6) :
    fderiv ℝ (fun p : StrongRayParameter =>
      Energy.action units (y + p.1 • w) 0 (strongRayAuxiliary a p)) z (0,u) = 0 := by
  let F (p : StrongRayParameter) := Energy.action units (y + p.1 • w) 0 (strongRayAuxiliary a p)
  change fderiv ℝ F z (0,u) = 0
  refine dense_strongCompactSlots.induction_on u
    (isClosed_eq ((fderiv ℝ F z).continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const) ?_
  intro v
  let d : StrongAux := fun q => includeScalar 6 (testSlot q v.val)
  let line (s : ℝ) : StrongRayParameter := (z.1,z.2 + s • d)
  have hl : HasDerivAt line (0,d) 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_const 0 z.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z.2)
  have hline₀ : z = line 0 := by simp [line]
  have hD : HasFDerivAt F (fderiv ℝ F z) z := hd.hasFDerivAt
  have hd' : HasDerivAt (F ∘ line) (fderiv ℝ F z (0,d)) 0 :=
    hD.comp_hasDerivAt_of_eq 0 hl hline₀
  have hcrit := hs.critical (testAux v.val) v.property
  have he : ∀ s, F (line s) = Energy.action units (y + z.1 • w) 0
      (strongRayAuxiliary a z + s • testAux v.val) := by
    intro s
    have hn : nativeAuxiliaryIncrement (s • d) = s • testAux v.val :=
      nativeAuxiliaryIncrement_test s v.val
    simp only [F,line,strongRayAuxiliary,nativeAuxiliaryIncrement_add,hn,add_assoc]
  exact hd'.unique (hcrit.congr_of_eventuallyEq (.of_forall he))

/-- Along a differentiable stationary curve only its free-data tangent
contributes to the derivative of the action. -/
private theorem strongRayAction_curve_hasDerivAt {y w : Amp} {a : Aux}
    {Z : ℝ → StrongAux} {s : ℝ} (hZ : DifferentiableAt ℝ Z s)
    (hd : DifferentiableAt ℝ (fun p : StrongRayParameter =>
      Energy.action units (y + p.1 • w) 0 (strongRayAuxiliary a p)) (s,Z s))
    (hs : Energy.Stationary units (y + s • w) 0 (strongRayAuxiliary a (s,Z s))) :
    HasDerivAt (fun t : ℝ => Energy.action units (y + t • w) 0 (strongRayAuxiliary a (t,Z t)))
      (fderiv ℝ (fun p : StrongRayParameter => Energy.action units (y + p.1 • w) 0
        (strongRayAuxiliary a p)) (s,Z s) (1,0)) s := by
  let F (p : StrongRayParameter) := Energy.action units (y + p.1 • w) 0 (strongRayAuxiliary a p)
  have hcurve : HasDerivAt (fun t : ℝ => ((t,Z t) : StrongRayParameter)) (1,deriv Z s) s :=
    (hasDerivAt_id s).prodMk hZ.hasDerivAt
  have hD : HasFDerivAt F (fderiv ℝ F (s,Z s)) (s,Z s) := hd.hasFDerivAt
  have hred := hD.comp_hasDerivAt s hcurve
  have hd₀ : fderiv ℝ F (s,Z s) (0,deriv Z s) = 0 :=
    strongRayAction_fderiv_auxiliary_eq_zero hd hs (deriv Z s)
  have he : fderiv ℝ F (s,Z s) (1,deriv Z s) = fderiv ℝ F (s,Z s) (1,0) := by
    rw [show ((1 : ℝ),deriv Z s) = (1,0) + (0,deriv Z s) by simp, map_add, hd₀, add_zero]
  simpa only [F,Function.comp_def,Prod.fst,Prod.snd,he] using hred

/-- The derivative of the constructed stationary action is the partial
derivative with respect to the physical free datum at fixed auxiliaries. -/
theorem continuation_entrance_reduced_action_hasDerivAt
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s))) ∧
      HasDerivAt (fun s : ℝ => Energy.action units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s)))
        (deriv (fun s : ℝ => Energy.action units (A.y t + s • w) 0 (A.a t)) 0) 0 := by
  obtain ⟨Z,hZ₀,hZ,hs,_,_⟩ := continuation_entrance_action_germ A t w hw
  obtain ⟨r,hr,hF⟩ := continuation_strongRay_action_contDiff A t w hw 4
  let F (p : StrongRayParameter) := Energy.action units (A.y t + p.1 • w) 0
    (strongRayAuxiliary (A.a t) p)
  have hd : DifferentiableAt ℝ F 0 :=
    (hF.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt (by norm_num)
  have hD : HasFDerivAt F (fderiv ℝ F 0) 0 := hd.hasFDerivAt
  have hfreeLine : HasDerivAt (fun s : ℝ => ((s,0) : StrongRayParameter)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : StrongAux))
  have hfree := hD.comp_hasDerivAt_of_eq 0 hfreeLine rfl
  have hfree' : HasDerivAt
      (fun s : ℝ => Energy.action units (A.y t + s • w) 0 (A.a t))
      (fderiv ℝ F 0 (1,0)) 0 := by
    convert hfree using 1
    funext s
    change _ = F (s,0)
    simp [F,strongRayAuxiliary,nativeAuxiliaryIncrement_zero']
  refine ⟨Z,hZ₀,hZ,hs,?_⟩
  rw [hfree'.deriv]
  have hd' : DifferentiableAt ℝ F ((0 : ℝ),Z 0) := hZ₀.symm ▸ hd
  simpa only [hZ₀,show ((0,0) : StrongRayParameter) = 0 from rfl] using strongRayAction_curve_hasDerivAt
    (hZ.differentiableAt (by norm_num)) hd' hs.self_of_nhds

private theorem hasDerivAt_fderivAlong {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} {γ : ℝ → X} {w : X} (v : X)
    (hγ : HasDerivAt γ w 0) (hF : DifferentiableAt ℝ (fderiv ℝ F) (γ 0)) :
    HasDerivAt (fun t => fderiv ℝ F (γ t) v) (fderiv ℝ (fderiv ℝ F) (γ 0) w v) 0 := by
  let evaluate : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (γ 0)) (γ 0) := hF.hasFDerivAt
  have hcomp := hDF.comp_hasDerivAt 0 hγ
  have hEval : HasFDerivAt evaluate evaluate (fderiv ℝ F (γ 0)) := evaluate.hasFDerivAt
  exact hEval.comp_hasDerivAt 0 hcomp

set_option maxHeartbeats 1400000 in
/-- The second derivative of the actual stationary action pairs the
full constrained first tangent with the free input in the action Hessian. -/
theorem continuation_entrance_reduced_action_hessian
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w) :
    ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, Z 0 = 0 ∧ ContDiffAt ℝ 4 Z 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s))) ∧
      iteratedDeriv 2 (fun s : ℝ => Energy.action units (A.y t + s • w) 0
        (strongRayAuxiliary (A.a t) (s,Z s))) 0 =
        iteratedFDeriv ℝ 2 (fun p : StrongRayParameter => Energy.action units
          (A.y t + p.1 • w) 0 (strongRayAuxiliary (A.a t) p)) 0 ![(1,deriv Z 0),(1,0)] := by
  obtain ⟨Z,hZ₀,hZ,hs,_,_⟩ := continuation_entrance_action_germ A t w hw
  obtain ⟨r,hr,hFr⟩ := continuation_strongRay_action_contDiff A t w hw 4
  let F (p : StrongRayParameter) := Energy.action units (A.y t + p.1 • w) 0
    (strongRayAuxiliary (A.a t) p)
  let L (t : ℝ) : StrongRayParameter := (t,Z t)
  let E : (StrongRayParameter →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
  have hL₀ : L 0 = 0 := by simp [L,hZ₀]
  have hL : HasDerivAt L (1,deriv Z 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hZ.differentiableAt (by norm_num)).hasDerivAt
  have hFr' : ContDiffOn ℝ 4 F (Metric.ball 0 r) := hFr
  have heq : deriv (F ∘ L) =ᶠ[𝓝 (0 : ℝ)] fun s => E (fderiv ℝ F (L s)) := by
    have hb : Metric.ball (0 : StrongRayParameter) r ∈ 𝓝 (L 0) := by
      rw [hL₀]
      exact Metric.ball_mem_nhds 0 hr
    have hLd : ∀ᶠ s in 𝓝 (0 : ℝ), L s ∈ Metric.ball (0 : StrongRayParameter) r :=
      hL.continuousAt.tendsto.eventually hb
    obtain ⟨U,hU,hZU⟩ := hZ.contDiffOn (le_refl (4 : ℕ∞ω)) (by simp)
    have hUi : interior U ∈ 𝓝 (0 : ℝ) := interior_mem_nhds.mpr hU
    filter_upwards [hLd,hUi,hs] with s hsr hsu hst
    have hFs : ContDiffAt ℝ 4 F (L s) := hFr'.contDiffAt (Metric.isOpen_ball.mem_nhds hsr)
    have hd : DifferentiableAt ℝ F (s,Z s) := hFs.differentiableAt (by norm_num)
    have hUs : U ∈ 𝓝 s := mem_of_superset (isOpen_interior.mem_nhds hsu) interior_subset
    have hZs : ContDiffAt ℝ 4 Z s := hZU.contDiffAt hUs
    have hZd : DifferentiableAt ℝ Z s := hZs.differentiableAt (by norm_num)
    exact (strongRayAction_curve_hasDerivAt (y := A.y t) (a := A.a t) (w := w) hZd hd hst).deriv
  have hFc : ContDiffAt ℝ 4 F 0 := hFr'.contDiffAt (Metric.ball_mem_nhds 0 hr)
  have hD : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hFc.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hD' : DifferentiableAt ℝ (fderiv ℝ F) (L 0) := hL₀.symm ▸ hD
  have hD₂ := hasDerivAt_fderivAlong (1,0) hL hD'
  refine ⟨Z,hZ₀,hZ,hs,?_⟩
  change iteratedDeriv 2 (F ∘ L) 0 = iteratedFDeriv ℝ 2 F 0 _
  have h₂ : iteratedDeriv 2 (F ∘ L) = deriv (deriv (F ∘ L)) := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h₂, heq.deriv_eq]
  change deriv (fun s => fderiv ℝ F (L s) (1,0)) 0 = _
  rw [hD₂.deriv,hL₀,iteratedFDeriv_two_apply]
  rfl

end QG.Scalar.Geometry.Dirichlet
