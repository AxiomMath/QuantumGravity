import QG.Scalar.Measurements.NullFaces.Charts.SeedEquatorOutgoingLabel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Null coordinates normalized by the radius on the tilted annular graph. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem tiltedTranslatedLabel {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ ∞ d O)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ O) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ O ∧
      ∃ Y : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ Y W ∧ Y p₀ = p₀.2 ∧
        ∀ p ∈ W, 0 < fderiv ℝ Y p (0,1) ∧ fderiv ℝ Y p (1,-d p/2) = 0 := by
  let c : ℝ × ℝ := (p₀.1,0)
  let S (q : ℝ × ℝ) := q + c
  let T (p : ℝ × ℝ) := p - c
  have hS : ContDiff ℝ ∞ S := contDiff_id.add contDiff_const
  have hT : ContDiff ℝ ∞ T := contDiff_id.sub contDiff_const
  have hST (p : ℝ × ℝ) : S (T p) = p := sub_add_cancel p c
  have hTp₀ : T p₀ = (0,p₀.2) := by ext <;> simp [T,c]
  have hp : (0,p₀.2) ∈ S ⁻¹' O := by
    rw [← hTp₀, mem_preimage, hST]
    exact hp₀
  let v (q : ℝ × ℝ) := -d (S q)/2
  have hv : ContDiffOn ℝ ∞ v (S ⁻¹' O) :=
    (hd.comp hS.contDiffOn (fun _ h => h)).neg.div_const 2
  obtain ⟨U,hU,hU₀,hUO,Y,hY,hY₀,_,hDY⟩ :=
    seedEquatorOutgoingLabel (hO.preimage hS.continuous) hv hp
  refine ⟨T ⁻¹' U,hU.preimage hT.continuous,?_,?_,Y ∘ T,
    hY.comp hT.contDiffOn (fun _ h => h),?_,?_⟩
  · change T p₀ ∈ U
    rwa [hTp₀]
  · intro p hp
    have hm : S (T p) ∈ O := hUO hp
    rwa [hST] at hm
  · exact (congrArg Y hTp₀).trans hY₀
  · intro p hp
    have hDT : HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      (hasFDerivAt_id p).sub_const c
    have h := ((hY.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p hDT
    have hD : fderiv ℝ (Y ∘ T) p = fderiv ℝ Y (T p) := by
      simpa using h.fderiv
    rw [hD]
    simpa only [v,hST] using hDY (T p) hp

private theorem tiltedTangent (L : (ℝ × ℝ) →L[ℝ] ℝ) (s d : ℝ)
    (hL : L (1,-d/2) = 0) :
    L (-s,1) = L (0,1) * (1-s*d/2) := by
  have h : ((-s,1) : ℝ × ℝ) = (-s) • ((1,-d/2) : ℝ × ℝ) +
      (1-s*d/2) • ((0,1) : ℝ × ℝ) := by
    ext
    · simp [smul_eq_mul]
    · simp [smul_eq_mul]
      ring
  rw [h,map_add,map_smul,map_smul,hL,smul_zero,zero_add,smul_eq_mul,mul_comm]

private def tiltedFirst (s R : ℝ) (hs : 0 < s) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (R-p.1/s,p.2)
  invFun q := (s*(R-q.1),q.2)
  left_inv p := by
    apply Prod.ext
    · change s*(R-(R-p.1/s)) = p.1
      field_simp
      ring
    · rfl
  right_inv q := by
    apply Prod.ext
    · change R-s*(R-q.1)/s = q.1
      field_simp
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A smooth local null chart in which the positive-radius tilted graph is the
diagonal. The scalar radial derivative of the second label is positive. -/
theorem seedMasterTiltedChart {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    {d : ℝ × ℝ → ℝ} (hd : ContDiffOn ℝ ∞ d O) {s R r₀ : ℝ}
    (hs : 0 < s) (hr₀ : 0 < r₀)
    (hp₀ : (s*(R-r₀),r₀) ∈ O) (hsp : s*d (s*(R-r₀),r₀) < 2) :
    ∃ F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (s*(R-r₀),r₀) ∈ F.source ∧ F.source ⊆ O ∩ {p | 0 < p.2} ∧
      (r₀,r₀) ∈ F.target ∧ ContDiffOn ℝ ∞ F F.source ∧
      ContDiffOn ℝ ∞ F.symm F.target ∧
      (∀ p, (F p).1 = R-p.1/s) ∧
      (∀ q ∈ F.target, (F.symm q).1 = s*(R-q.1)) ∧
      ∃ β : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ β F.source ∧
        (∀ p ∈ F.source, 0 < β p ∧
          fderiv ℝ F p (0,1) = (0,β p) ∧
          fderiv ℝ F p (1,-d p/2) = (-1/s,0)) ∧
        ∀ r, (s*(R-r),r) ∈ F.source →
          F (s*(R-r),r) = (r,r) ∧ β (s*(R-r),r) * (1-s*d (s*(R-r),r)/2) = 1 := by
  let Γ (r : ℝ) := (s*(R-r),r)
  let A := tiltedFirst s R hs
  have hA : ContDiff ℝ ∞ (A : (ℝ × ℝ) → (ℝ × ℝ)) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => (R-p.1/s,p.2))
    fun_prop
  have hAi : ContDiff ℝ ∞ (A.symm : (ℝ × ℝ) → (ℝ × ℝ)) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => (s*(R-p.1),p.2))
    fun_prop
  have hΓ : ContDiff ℝ ∞ Γ := by unfold Γ; fun_prop
  have hΓ' (r : ℝ) : HasDerivAt Γ (-s,1) r := by
    have h := ((hasDerivAt_const r R).sub (hasDerivAt_id' r)).const_mul s
    simpa [Γ] using h.prodMk (hasDerivAt_id' r)
  have hAΓ (r : ℝ) : (A (Γ r)).1 = r := congrArg Prod.fst (A.apply_symm_apply (r,r))
  obtain ⟨W,hW,hW₀,hWO,Y,hY,_,hYD⟩ := tiltedTranslatedLabel hO hd hp₀
  let I := Γ ⁻¹' W
  let y := Y ∘ Γ
  have hI : IsOpen I := hW.preimage hΓ.continuous
  have hI₀ : r₀ ∈ I := hW₀
  have hy : ContDiffOn ℝ ∞ y I := hY.comp hΓ.contDiffOn (fun _ h => h)
  have hyD (r : ℝ) (hr : r ∈ I) :
      HasDerivAt y (fderiv ℝ Y (Γ r) (0,1) * (1-s*d (Γ r)/2)) r := by
    have h := ((hY.contDiffAt (hW.mem_nhds hr)).differentiableAt (by simp)).hasFDerivAt
    simpa only [tiltedTangent _ _ _ (hYD (Γ r) hr).2] using h.comp_hasDerivAt r (hΓ' r)
  have hy₀ : 0 < deriv y r₀ := by
    rw [(hyD r₀ hI₀).deriv]
    exact mul_pos (hYD _ hW₀).1 (by change 0 < 1-s*d (s*(R-r₀),r₀)/2; linarith)
  let J := I ∩ deriv y ⁻¹' Ioi (0 : ℝ)
  have hJ : IsOpen J := (hy.continuousOn_deriv_of_isOpen hI (by simp)).isOpen_inter_preimage
    hI isOpen_Ioi
  have hJ₀ : r₀ ∈ J := ⟨hI₀,hy₀⟩
  have hyAt (r : ℝ) (hr : r ∈ I) : ContDiffAt ℝ ∞ y r := hy.contDiffAt (hI.mem_nhds hr)
  let K₀ := (hyAt r₀ hI₀).toOpenPartialHomeomorph y
    (((hyD r₀ hI₀).differentiableAt.hasDerivAt).hasFDerivAt_equiv hy₀.ne') (by simp)
  let K := K₀.restrOpen J hJ
  have hK₀ : r₀ ∈ K.source :=
    ⟨(hyAt r₀ hI₀).mem_toOpenPartialHomeomorph_source _ _, hJ₀⟩
  have hKtar : Y (Γ r₀) ∈ K.target := K.map_source hK₀
  have hKpos (z : ℝ) (hz : z ∈ K.target) : 0 < deriv y (K.symm z) := by
    have h : K.symm z ∈ K₀.source ∩ J := K.map_target hz
    exact h.2.2
  have hKy (z : ℝ) (hz : z ∈ K.target) : HasDerivAt K (deriv y (K.symm z)) (K.symm z) := by
    have h : K.symm z ∈ K₀.source ∩ J := K.map_target hz
    exact (hyD _ h.2.1).differentiableAt.hasDerivAt
  have hKi : ContDiffOn ℝ ∞ K.symm K.target := by
    intro z hz
    have h : K.symm z ∈ K₀.source ∩ J := K.map_target hz
    exact (K.contDiffAt_symm_deriv (hKpos z hz).ne' hz (hKy z hz)
      (hyAt _ h.2.1)).contDiffWithinAt
  let B (p : ℝ × ℝ) := K.symm (Y p)
  let V := (W ∩ Y ⁻¹' K.target) ∩ ((fun p => (A p).1) ⁻¹' K.source ∩ {p : ℝ × ℝ | 0 < p.2})
  have hFirst : Continuous (fun p : ℝ × ℝ => (A p).1) := hA.continuous.fst
  have hV : IsOpen V := (hY.continuousOn.isOpen_inter_preimage hW K.open_target).inter
    ((K.open_source.preimage hFirst).inter (isOpen_lt continuous_const continuous_snd))
  have hV₀ : Γ r₀ ∈ V := ⟨⟨hW₀,hKtar⟩,⟨by rw [mem_preimage,hAΓ]; exact hK₀,hr₀⟩⟩
  have hB : ContDiffOn ℝ ∞ B V := hKi.comp (hY.mono fun _ h => h.1.1) (fun _ h => h.1.2)
  let β (p : ℝ × ℝ) := fderiv ℝ B p (0,1)
  have hβ : ContDiffOn ℝ ∞ β V :=
    (hB.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
  have hBD (p : ℝ × ℝ) (hp : p ∈ V) :
      0 < β p ∧ fderiv ℝ B p (1,-d p/2) = 0 := by
    have hk := K.hasDerivAt_symm hp.1.2 (hKpos _ hp.1.2).ne' (hKy _ hp.1.2)
    have hy' := (hY.contDiffAt (hW.mem_nhds hp.1.1)).differentiableAt (by simp)
    have hDer := (hk.hasFDerivAt.comp p hy'.hasFDerivAt).fderiv
    have hEval (e : ℝ × ℝ) :
        fderiv ℝ B p e = (deriv y (K.symm (Y p)))⁻¹ * fderiv ℝ Y p e := by
      change fderiv ℝ (K.symm ∘ Y) p e = _
      rw [hDer]
      simp [smul_eq_mul, mul_comm]
    exact ⟨by change 0 < fderiv ℝ B p (0,1); rw [hEval]
              exact mul_pos (inv_pos.mpr (hKpos _ hp.1.2)) (hYD p hp.1.1).1,
      by rw [hEval, (hYD p hp.1.1).2, mul_zero]⟩
  have hFibre : 0 < deriv (fun r => B ((Γ r₀).1,r)) r₀ := by
    have h : HasFDerivAt B (fderiv ℝ B (Γ r₀)) ((Γ r₀).1,r₀) :=
      ((hB.contDiffAt (hV.mem_nhds hV₀)).differentiableAt (by simp)).hasFDerivAt
    have hD : HasDerivAt (fun r => B ((Γ r₀).1,r)) (β (Γ r₀)) r₀ :=
      h.comp_hasDerivAt r₀ ((hasDerivAt_const r₀ (Γ r₀).1).prodMk (hasDerivAt_id' r₀))
    rw [hD.deriv]
    exact (hBD _ hV₀).1
  obtain ⟨H,hH₀,hHV,hHEq,hHi,_⟩ := seedIncoming_positiveFibreInverse hV hB hV₀ hFibre
  let F := H.transHomeomorph A
  have hF (p : ℝ × ℝ) : F p = (R-p.1/s,B p) := by
    change A (H p) = _
    rw [hHEq]
    rfl
  have hFF : ContDiffOn ℝ ∞ F F.source := by
    have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (R-p.1/s,B p)) F.source :=
      (contDiffOn_const.sub (contDiffOn_fst.div_const s)).prodMk (hB.mono hHV)
    exact h.congr (fun p _ => hF p)
  have hFi : ContDiffOn ℝ ∞ F.symm F.target :=
    hHi.comp hAi.contDiffOn (fun _ h => h)
  have hDiag (r : ℝ) (hr : Γ r ∈ F.source) : F (Γ r) = (r,r) := by
    have hrV := hHV hr
    have hrK : r ∈ K.source := hAΓ r ▸ hrV.2.1
    have hrB : B (Γ r) = r := K.left_inv hrK
    rw [hF]
    exact Prod.ext (hAΓ r) hrB
  have hβEq (r : ℝ) (hr : Γ r ∈ F.source) :
      β (Γ r) * (1-s*d (Γ r)/2) = 1 := by
    have hb := ((hB.contDiffAt (hV.mem_nhds (hHV hr))).differentiableAt (by simp)).hasFDerivAt
    have hdg := hb.comp_hasDerivAt r (hΓ' r)
    have hid : HasDerivAt (B ∘ Γ) 1 r := by
      apply (hasDerivAt_id' r).congr_of_eventuallyEq
      filter_upwards [hΓ.continuous.continuousAt.preimage_mem_nhds (F.open_source.mem_nhds hr)] with t ht
      have he := hDiag t ht
      rw [hF] at he
      exact congrArg Prod.snd he
    rw [← tiltedTangent _ _ _ (hBD _ (hHV hr)).2]
    exact hdg.unique hid
  refine ⟨F,hH₀,fun p hp => ⟨hWO (hHV hp).1.1,(hHV hp).2.2⟩,?_,hFF,hFi,
    fun p => congrArg Prod.fst (hF p),?_,β,hβ.mono hHV,?_,fun r hr => ⟨hDiag r hr,hβEq r hr⟩⟩
  · rw [← hDiag r₀ hH₀]
    exact F.map_source hH₀
  · intro q hq
    have h := congrArg Prod.fst ((hF (F.symm q)).symm.trans (F.right_inv hq))
    change R-(F.symm q).1/s = q.1 at h
    rw [mul_comm s]
    apply (div_eq_iff hs.ne').mp
    linarith
  · intro p hp
    have hpV := hHV hp
    have hB' := ((hB.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)).hasFDerivAt
    have hDate : HasDerivAt (fun u : ℝ => R-u/s) (-1/s) p.1 := by
      simpa only [neg_div] using ((hasDerivAt_id' p.1).div_const s).const_sub R
    have hA' := hDate.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h := (hA'.prodMk hB').congr_of_eventuallyEq (Eventually.of_forall hF)
    refine ⟨(hBD p hpV).1,?_,?_⟩
    · rw [h.fderiv]
      simp [β]
    · rw [h.fderiv]
      simp [(hBD p hpV).2]

/-- A common diagonal interval and open target square for the local Cauchy solution. -/
theorem seedMasterTiltedChart_square
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {s R r₀ : ℝ}
    (h₀ : (s*(R-r₀),r₀) ∈ F.source) (hT : (r₀,r₀) ∈ F.target)
    (hDiag : ∀ r, (s*(R-r),r) ∈ F.source → F (s*(R-r),r) = (r,r)) :
    ∃ ε > 0, ball r₀ ε ×ˢ ball r₀ ε ⊆ F.target ∧
      ∀ r ∈ ball r₀ ε, (s*(R-r),r) ∈ F.source ∧ F.symm (r,r) = (s*(R-r),r) := by
  let Γ (r : ℝ) := (s*(R-r),r)
  have hΓ : Continuous Γ := by unfold Γ; fun_prop
  let V := F.target ∩ (Γ ∘ Prod.fst) ⁻¹' F.source
  have hV : IsOpen V := F.open_target.inter (F.open_source.preimage (hΓ.comp continuous_fst))
  have hV₀ : (r₀,r₀) ∈ V := ⟨hT,h₀⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hV₀)
  have hSquare (q : ℝ × ℝ) (hq : q ∈ ball r₀ ε ×ˢ ball r₀ ε) : q ∈ V := by
    apply hball
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hq.1, mem_ball.mp hq.2⟩
  refine ⟨ε,hε,fun q hq => (hSquare q hq).1,?_⟩
  intro r hr
  have hm : Γ r ∈ F.source := (hSquare (r,r) ⟨hr,hr⟩).2
  exact ⟨hm,(congrArg F.symm (hDiag r hm)).symm.trans (F.left_inv hm)⟩

end QG.Scalar.Laboratory
