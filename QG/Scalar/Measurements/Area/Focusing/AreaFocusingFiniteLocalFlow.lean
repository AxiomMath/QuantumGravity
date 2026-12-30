import QG.Scalar.Geometry.Spacetime.SmoothLocalFlow

/-! Finite-order signed local flows using the existing compact-path Picard equation. -/

noncomputable section

open Filter Set Metric MeasureTheory intervalIntegral
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry

open private pathApply pathApplyL continuous_pathCompose hasFDerivAt_pathCompose
  from QG.Scalar.Geometry.Spacetime.CompactPathComposition
open private lowerShear from QG.Scalar.Geometry.Spacetime.SmoothScaledIVP
open private scaled_ivp_unique scaled_ivp_of_curve from QG.Scalar.Geometry.Spacetime.SmoothLocalFlow

section PathComposition

universe u v

variable {K : Type v} {E : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private theorem contDiff_pathCompose_nat (n : ℕ) {G : Type u}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : C(E,G)) (hg : ContDiff ℝ n g) : ContDiff ℝ n (pathCompose (K := K) g) := by
  induction n generalizing G with
  | zero =>
    exact contDiff_zero.mpr (continuous_pathCompose g)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hg ⊢
    obtain ⟨hD,_,hG⟩ := hg
    let D : C(E,E →L[ℝ] G) := ⟨fderiv ℝ g,hG.continuous⟩
    have hComp := ih D hG
    have hDer (w : C(K,E)) := hasFDerivAt_pathCompose (D := D)
      (f := g) (fun x => (hD x).hasFDerivAt) w
    refine ⟨fun w => (hDer w).differentiableAt, ?_, ?_⟩
    · simp
    · convert (pathApplyL (K := K) (E := E) (F := G)).contDiff.comp hComp using 1
      funext w
      change fderiv ℝ (pathCompose g) w = pathApply (D.comp w)
      exact (hDer w).fderiv

end PathComposition

section ScaledIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- The Picard integral equation on `[0,1]` solves jointly with the regularity of the vector field in
the initial point and the signed elapsed time near `(x₀,0)`. -/
private theorem exists_contDiff_scaled_ivp {n : ℕ} (hn : 1 ≤ n)
    (f : C(E,E)) (hf : ContDiff ℝ n f) (x₀ : E) :
    ∃ (W : Set (E × ℝ)) (Ψ : E × ℝ → C(UnitInterval,E)),
      IsOpen W ∧ (x₀,0) ∈ W ∧ ContDiffOn ℝ n Ψ W ∧
      ∀ z ∈ W, Ψ z = pathConst z.1 + z.2 • pathPrimitive (f.comp (Ψ z)) := by
  have hn₁ : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn₀ : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn₁).ne'
  let P := C(UnitInterval,E)
  let Z := E × ℝ
  let M : P → P := pathPrimitive ∘ pathCompose f
  let x : Z × P := ((x₀,0),pathConst x₀)
  let Q (y : Z × P) : Z × P := (y.1,y.2 - pathConst y.1.1 - y.1.2 • M y.2)
  let q (z : Z) : Z × P := (z,0)
  have hM : ContDiff ℝ n M := pathPrimitive.contDiff.comp (contDiff_pathCompose_nat n f hf)
  have hQ : ContDiff ℝ n Q :=
    contDiff_fst.prodMk ((contDiff_snd.sub (pathConst.contDiff.comp contDiff_fst.fst)).sub
      (contDiff_fst.snd.smul (hM.comp contDiff_snd)))
  have hQx : Q x = q (x₀,0) := by simp [Q,x,q]
  let A : Z →L[ℝ] P := pathConst.comp (ContinuousLinearMap.fst ℝ E ℝ) +
    (ContinuousLinearMap.snd ℝ E ℝ).smulRight (M x.2)
  let D := lowerShear A
  have hDx : HasFDerivAt Q (D : (Z × P) →L[ℝ] (Z × P)) x := by
    let F := ContinuousLinearMap.fst ℝ Z P
    let G := ContinuousLinearMap.snd ℝ Z P
    have hA := (pathConst.comp ((ContinuousLinearMap.fst ℝ E ℝ).comp F)).hasFDerivAt (x := x)
    have hT := ((ContinuousLinearMap.snd ℝ E ℝ).comp F).hasFDerivAt (x := x)
    have hMx := ((hM.differentiable hn₀ x.2).hasFDerivAt).comp x
      (G.hasFDerivAt (x := x))
    have h := (F.hasFDerivAt (x := x)).prodMk
      ((G.hasFDerivAt (x := x)).sub hA |>.sub (hT.smul hMx))
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      apply Prod.ext
      · rfl
      · change y.2 - (pathConst y.1.1 + y.1.2 • M x.2) =
          y.2 - pathConst y.1.1 - (x.1.2 • _ + y.1.2 • M x.2)
        simp [x,sub_sub]
  let C := hQ.contDiffAt.toOpenPartialHomeomorph Q hDx hn₀
  have hxC : x ∈ C.source := hQ.contDiffAt.mem_toOpenPartialHomeomorph_source hDx hn₀
  have hTx : Q x ∈ C.target := C.map_source hxC
  have hInvX : C.symm (Q x) = x := C.left_inv hxC
  let V : Set (Z × P) := {y | (fderiv ℝ Q y).IsInvertible}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hQ.continuous_fderiv hn₀)
  have hxV : x ∈ V := ⟨D,hDx.fderiv.symm⟩
  let T := C.target ∩ C.symm ⁻¹' V
  have hT : IsOpen T := C.continuousOn_symm.isOpen_inter_preimage C.open_target hV
  have hInvS : ContDiffOn ℝ n C.symm T := by
    intro y hy
    obtain ⟨L,hL⟩ := hy.2
    have hQy := hQ.differentiable hn₀ (C.symm y)
    exact (C.contDiffAt_symm hy.1 (hL.symm ▸ hQy.hasFDerivAt) hQ.contDiffAt).contDiffWithinAt
  have hq : ContDiff ℝ n q := contDiff_id.prodMk contDiff_const
  let W := q ⁻¹' T
  have hW : IsOpen W := hT.preimage hq.continuous
  have hxW : (x₀,0) ∈ W := by
    change q (x₀,0) ∈ T
    rw [← hQx]
    refine ⟨hTx,?_⟩
    change C.symm (Q x) ∈ V
    rwa [hInvX]
  let Ψ (z : Z) := (C.symm (q z)).2
  have hΨ : ContDiffOn ℝ n Ψ W :=
    (hInvS.comp hq.contDiffOn (fun _ hz => hz)).snd
  refine ⟨W,Ψ,hW,hxW,hΨ,fun z hz => ?_⟩
  have he := C.right_inv (show q z ∈ C.target from hz.1)
  change Q (C.symm (q z)) = q z at he
  have hFirst : (C.symm (q z)).1 = z := congrArg Prod.fst he
  have hSecond : Ψ z - pathConst z.1 - z.2 • M (Ψ z) = 0 := by
    have h := congrArg Prod.snd he
    simpa only [Q,hFirst,Ψ,q] using h
  exact sub_eq_iff_eq_add.mp ((sub_eq_zero.mp hSecond)) |>.trans (add_comm _ _)

end ScaledIVP

section LocalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_contDiff_flow_of_global_lipschitz {n : ℕ} (hn : 1 ≤ n)
    (f : C(E,E)) (hf : ContDiff ℝ n f)
    {K : ℝ≥0} (hLip : LipschitzWith K f) (x₀ : E) :
    ∃ ρ > (0 : ℝ), ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ n Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
      ∀ x ∈ ball x₀ ρ, Φ (x,0) = x ∧
        ∀ t ∈ Ioo (-ρ) ρ, HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  obtain ⟨W,Ψ,hW,hW0,hΨ,hScaled⟩ := exists_contDiff_scaled_ivp hn f hf x₀
  obtain ⟨r,hr,ε,hε,hExist⟩ :=
    (hf.contDiffAt.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn))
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
  have hΦ : ContDiffOn ℝ n Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) :=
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

/-- A finite-order differentiable autonomous vector field on an open set admits a jointly
differentiable signed flow of the same order, with all trajectories remaining inside the open set. -/
theorem exists_contDiff_local_flow {n : ℕ} (hn : 1 ≤ n)
    {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContDiffOn ℝ n f U) {x₀ : E} (hx : x₀ ∈ U) :
    ∃ ρ > (0 : ℝ), ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ n Φ (ball x₀ ρ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ x ∈ ball x₀ ρ, Φ (x,0) = x) ∧
      ∀ x ∈ ball x₀ ρ, ∀ t ∈ Ioo (-ρ) ρ, Φ (x,t) ∈ U ∧
        HasDerivAt (fun s => Φ (x,s)) (f (Φ (x,t))) t := by
  have hn₁ : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hn₀ : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le hn₁).ne'
  obtain ⟨R,hR,hRsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let β : ContDiffBump x₀ := ⟨R/4,R/2,by positivity,by linarith⟩
  let g (x : E) := β x • f x
  have hSup : tsupport (β : E → ℝ) ⊆ ball x₀ R := by
    rw [β.tsupport_eq]
    exact closedBall_subset_ball (by change R/2 < R; linarith)
  have hg : ContDiff ℝ n g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hxR : x ∈ ball x₀ R
    · exact (β.contDiff.of_le (by simp : (n : WithTop ℕ∞) ≤ ∞)).contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hRsub hxR)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (β : E → ℝ)).isOpen_compl.mem_nhds
        (show x ∉ tsupport (β : E → ℝ) from fun h => hxR (hSup h))] with y hy
      simp only [g,image_eq_zero_of_notMem_tsupport hy,zero_smul]
  have hDC := (hg.continuous_fderiv hn₀).norm
  obtain ⟨K,hK⟩ := (isCompact_closedBall x₀ β.rOut).bddAbove_image hDC.continuousOn
  let K' : ℝ≥0 := ⟨max 0 K,le_max_left _ _⟩
  have hLip : LipschitzWith K' g := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable hn₀)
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
  obtain ⟨r,hr,Φ,hΦ,hFlow⟩ := exists_contDiff_flow_of_global_lipschitz hn G hg hLip x₀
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

end LocalFlow

end QG.Scalar.Laboratory
