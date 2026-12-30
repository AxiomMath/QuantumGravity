import QG.Scalar.Geometry.Spacetime.SmoothScaledIVP
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Short signed smooth autonomous flows in finite-dimensional normed spaces. -/

noncomputable section
open Filter Set Metric MeasureTheory intervalIntegral
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem scaled_ivp_unique [CompleteSpace E] (f : C(E,E)) {K : ℝ≥0} (hLip : LipschitzWith K f)
    {x : E} {t : ℝ} (hSmall : |t| * (K : ℝ) < 1) {v w : C(UnitInterval,E)}
    (hv : v = pathConst x + t • pathPrimitive (f.comp v))
    (hw : w = pathConst x + t • pathPrimitive (f.comp w)) : v = w := by
  have hSub : v - w = t • pathPrimitive (f.comp v - f.comp w) := by
    rw [map_sub,smul_sub]
    nth_rewrite 1 [hv,hw]
    abel
  have hNorm (g : C(UnitInterval,E)) : ‖pathPrimitive g‖ ≤ ‖g‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg g)).2
    intro r
    rw [pathPrimitive_apply]
    have h := norm_integral_le_of_norm_le_const
      (fun s (_ : s ∈ uIoc (0 : ℝ) (r : ℝ)) => g.norm_coe_le_norm (projIcc 0 1 zero_le_one s))
    rw [sub_zero,abs_of_nonneg r.property.1] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) r.property.2)
  have hL : ‖f.comp v - f.comp w‖ ≤ (K : ℝ) * ‖v-w‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro r
    have h := hLip.dist_le_mul (v r) (w r)
    rw [dist_eq_norm,dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm r) K.coe_nonneg)
  have h := calc
    ‖v - w‖ = |t| * ‖pathPrimitive (f.comp v - f.comp w)‖ := by rw [hSub,norm_smul,Real.norm_eq_abs]
    _ ≤ |t| * ‖f.comp v - f.comp w‖ := mul_le_mul_of_nonneg_left (hNorm _) (abs_nonneg _)
    _ ≤ (|t| * (K : ℝ)) * ‖v - w‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  have hZero : ‖v-w‖ = 0 := by
    by_contra hne
    have hPos : 0 < ‖v-w‖ := lt_of_le_of_ne (norm_nonneg _) (fun h => hne h.symm)
    have hLt := mul_lt_mul_of_pos_right hSmall hPos
    rw [one_mul] at hLt
    exact (not_lt_of_ge h) hLt
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

private theorem scaled_ivp_of_curve (f : C(E,E)) {x : E} {t ε : ℝ}
    (ht : t ∈ Ioo (-ε) ε) {α : ℝ → E} (hα0 : α 0 = x)
    (hα : ∀ s ∈ Ioo (-ε) ε, HasDerivAt α (f (α s)) s) :
    ∃ w : C(UnitInterval,E), (∀ r, w r = α (t * r)) ∧
      w = pathConst x + t • pathPrimitive (f.comp w) := by
  have hScale (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : t*r ∈ Ioo (-ε) ε := by
    have hs : |t*r| ≤ |t| := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hr.2
    exact abs_lt.mp (hs.trans_lt (abs_lt.mpr ht))
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => α (t*s)) (t • f (α (t*r))) r :=
    (hα _ (hScale r hr)).scomp r (hasDerivAt_const_mul t)
  let w : C(UnitInterval,E) := ⟨fun r => α (t*r),
    continuousOn_iff_continuous_domRestrict.mp
      (HasDerivAt.continuousOn fun r hr => hd r hr)⟩
  refine ⟨w,fun _ => rfl,?_⟩
  ext r
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,pathConst_apply,pathPrimitive_apply]
  have hDom : uIcc (0 : ℝ) (r : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le r.property.1]
    exact Icc_subset_Icc_right r.property.2
  have hEq (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) (r : ℝ)) :
      extendPath (f.comp w) s = f (α (t*s)) := by
    exact congrArg (fun z : UnitInterval => f (w z)) (projIcc_of_mem zero_le_one (hDom hs))
  have hint : IntervalIntegrable (fun s => t • f (α (t*s))) volume 0 r :=
    (((continuous_extendPath (f.comp w)).const_smul t).intervalIntegrable _ _).congr
      (fun s hs => congrArg (t • ·) (hEq s (uIoc_subset_uIcc hs)))
  have hFTC := integral_eq_sub_of_hasDerivAt (fun s hs => hd s (hDom hs)) hint
  rw [← intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_congr (f := fun s => t • extendPath (f.comp w) s) (g := fun s => t • f (α (t*s)))
    (fun s hs => congrArg (t • ·) (hEq s hs)),hFTC]
  change α (t * r) = x + (α (t*r) - α (t*0))
  simp [hα0]

private theorem exists_smooth_flow_of_global_lipschitz (f : C(E,E)) (hf : ContDiff ℝ ∞ f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) (x₀ : E) :
    ∃ ρ > (0 : ℝ), ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ ∞ Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
      ∀ x ∈ ball x₀ ρ, Φ (x,0) = x ∧
        ∀ t ∈ Ioo (-ρ) ρ, HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  obtain ⟨W,Ψ,hW,hW0,hΨ,hScaled⟩ := exists_smooth_scaled_ivp f hf x₀
  obtain ⟨r,hr,ε,hε,hExist⟩ :=
    (hf.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
      |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt (0 : ℝ)
  let Ω := W ∩ (ball x₀ r ×ˢ Ioo (-ε) ε) ∩ {z : E × ℝ | |z.2| * (K : ℝ) < 1}
  have hΩ : IsOpen Ω := (hW.inter (isOpen_ball.prod isOpen_Ioo)).inter
    (isOpen_lt (continuous_snd.abs.mul continuous_const) continuous_const)
  have hΩ0 : (x₀,(0 : ℝ)) ∈ Ω := ⟨⟨hW0,mem_ball_self hr,by constructor <;> linarith⟩,by simp⟩
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hΩ0)
  have hRect : ball x₀ ρ ×ˢ Ioo (-ρ) ρ ⊆ Ω := by
    intro z hz
    apply hBall
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hz.1,by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr hz.2⟩
  let Φ (z : E × ℝ) := Ψ z unitEnd
  let ev : C(UnitInterval,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ unitEnd
  have hΦ : ContDiffOn ℝ ∞ Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) :=
    ev.contDiff.comp_contDiffOn (hΨ.mono (fun _ hz => (hRect hz).1.1))
  refine ⟨ρ,hρ,Φ,hΦ,fun x hx => ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
  have hxR := (hRect (show (x,(0 : ℝ)) ∈ ball x₀ ρ ×ˢ Ioo (-ρ) ρ from ⟨hx,h0⟩)).1.2.1
  obtain ⟨α,hα0,hα⟩ := hExist x (ball_subset_closedBall hxR)
  simp only [zero_sub,zero_add] at hα
  have hAgree (t : ℝ) (ht : t ∈ Ioo (-ρ) ρ) : Φ (x,t) = α t := by
    have hz := hRect (show (x,t) ∈ ball x₀ ρ ×ˢ Ioo (-ρ) ρ from ⟨hx,ht⟩)
    obtain ⟨w,hw,hEq⟩ := scaled_ivp_of_curve f hz.1.2.2 hα0 hα
    have he := scaled_ivp_unique f hLip hz.2 (hScaled (x,t) hz.1.1) hEq
    change Ψ (x,t) unitEnd = _
    rw [he,hw]
    simp [unitEnd]
  refine ⟨(hAgree _ h0).trans hα0,fun t ht => ?_⟩
  have htε := (hRect (show (x,t) ∈ ball x₀ ρ ×ˢ Ioo (-ρ) ρ from ⟨hx,ht⟩)).1.2.2
  rw [hAgree _ ht]
  exact (hα t htε).congr_of_eventuallyEq <|
    mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hAgree s hs

/-- A smooth autonomous vector field on an open set admits a jointly
smooth signed flow, with all trajectories remaining inside the open set. -/
theorem exists_smooth_local_flow {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ ρ > (0 : ℝ), ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ ∞ Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ x ∈ ball x₀ ρ, Φ (x,0) = x) ∧
      ∀ x ∈ ball x₀ ρ, ∀ t ∈ Ioo (-ρ) ρ, Φ (x,t) ∈ U ∧
        HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  obtain ⟨R,hR,hRsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let β : ContDiffBump x₀ := ⟨R/4,R/2,by positivity,by linarith⟩
  let g (x : E) := β x • f x
  have hSup : tsupport (β : E → ℝ) ⊆ ball x₀ R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by change R/2 < R; linarith)
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hxR : x ∈ ball x₀ R
    · exact β.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hRsub hxR)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : E → ℝ)).isOpen_compl.mem_nhds
        (show x ∉ tsupport (β : E → ℝ) from fun h => hxR (hSup h))] with y hy
      simp only [g,image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hDC := (hg.continuous_fderiv (by simp)).norm
  obtain ⟨K,hK⟩ := (isCompact_closedBall x₀ β.rOut).bddAbove_image hDC.continuousOn
  let K' : ℝ≥0 := ⟨max 0 K,le_max_left _ _⟩
  have hLip : LipschitzWith K' g := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by simp))
    intro y
    change ‖fderiv ℝ g y‖ ≤ max 0 K
    by_cases hy : y ∈ closedBall x₀ β.rOut
    · exact (hK ⟨y,hy,rfl⟩).trans (le_max_right _ _)
    · have hZ : g =ᶠ[𝓝 y] (fun _ => 0) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (show y ∉ closedBall x₀ β.rOut from hy)]
          with z hz
        have hNot : z ∉ tsupport (β : E → ℝ) := by rwa [β.tsupport_eq]
        simp only [g,image_eq_zero_of_notMem_tsupport hNot,zero_smul]
      have hZero : fderiv ℝ g y = 0 :=
        hZ.fderiv_eq.trans (hasFDerivAt_const (0 : E) y).fderiv
      rw [hZero,norm_zero]
      exact le_max_left (0 : ℝ) K
  let G : C(E,E) := ⟨g,hg.continuous⟩
  obtain ⟨r,hr,Φ,hΦ,hFlow⟩ := exists_smooth_flow_of_global_lipschitz G hg hLip x₀
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hDom : (x₀,(0 : ℝ)) ∈ ball x₀ r ×ˢ Ioo (-r) r := ⟨mem_ball_self hr,h0⟩
  have hAt := (hΦ.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hDom)).tendsto
  have hX : Φ (x₀,0) = x₀ := (hFlow x₀ (mem_ball_self hr)).1
  have hClose : ∀ᶠ z in 𝓝 (x₀,(0 : ℝ)), Φ z ∈ ball x₀ β.rIn :=
    hAt.eventually (hX.symm ▸ ball_mem_nhds x₀ β.rIn_pos)
  have hNear : ∀ᶠ z in 𝓝 (x₀,(0 : ℝ)), z ∈ ball x₀ r ×ˢ Ioo (-r) r :=
    (isOpen_ball.prod isOpen_Ioo).mem_nhds hDom
  obtain ⟨ρ,hρ,hRect⟩ := Metric.mem_nhds_iff.mp (hNear.and hClose)
  have hSub : ball x₀ ρ ×ˢ Ioo (-ρ) ρ ⊆ {z | z ∈ ball x₀ r ×ˢ Ioo (-r) r ∧ Φ z ∈ ball x₀ β.rIn} := by
    intro z hz
    apply hRect
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hz.1,by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr hz.2⟩
  have hZero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ,hρ⟩
  refine ⟨ρ,hρ,Φ,hΦ.mono (fun _ hz => (hSub hz).1),fun x hx => ?_,fun x hx t ht => ?_⟩
  · have hz := hSub (show (x,(0 : ℝ)) ∈ ball x₀ ρ ×ˢ Ioo (-ρ) ρ from ⟨hx,hZero⟩)
    exact (hFlow x hz.1.1).1
  · have hz := hSub (show (x,t) ∈ ball x₀ ρ ×ˢ Ioo (-ρ) ρ from ⟨hx,ht⟩)
    have hSmall : Φ (x,t) ∈ closedBall x₀ β.rIn := ball_subset_closedBall hz.2
    have he : G (Φ (x,t)) = f (Φ (x,t)) := by
      change β (Φ (x,t)) • f (Φ (x,t)) = f (Φ (x,t))
      rw [β.one_of_mem_closedBall hSmall,one_smul]
    refine ⟨hRsub (ball_subset_ball (by change R/4 ≤ R; linarith) hz.2),?_⟩
    exact he ▸ (hFlow x hz.1.1).2 t hz.1.2

end QG.Scalar.Geometry
