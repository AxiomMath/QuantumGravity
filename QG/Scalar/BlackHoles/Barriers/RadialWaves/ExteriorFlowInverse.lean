import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorFlow

/-! Smooth characteristic labels from the inverse complete flow. -/

noncomputable section

open Set Filter Function QG.ScalarModel.BH
open scoped ContDiff Topology

namespace QG.Scalar.Barriers

/-- The inverse of the solved flow labels each point by its unique
position at the anchor date. The label has a positive spatial derivative
and satisfies the transport equation of the original scalar field. -/
theorem completeScalarFlow_label {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t₀ : ℝ)
    (hb : ∀ R > (0 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc (t₀-R) (t₀+R), ∀ y, |f (t,y)| ≤ C) :
    ∃ (u : Plane → ℝ) (label : Plane → ℝ), ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ label ∧
      (∀ s, u (s,t₀) = s) ∧
      (∀ s t, HasDerivAt (fun z => u (s,z)) (f (t,u (s,t))) t) ∧
      (∀ s t, label (t,u (s,t)) = s) ∧
      ∀ p, u (label p,p.1) = p.2 ∧ 0 < dr label p ∧ dv label p + f p * dr label p = 0 := by
  obtain ⟨u,hU,hinit,hode,hlabel⟩ := completeScalarFlow hf t₀ hb
  have hm (t : ℝ) : StrictMono (fun s => u (s,t)) :=
    strictMono_of_deriv_pos fun s => by rw [(hlabel s t).deriv]; exact Real.exp_pos _
  have hd (s t : ℝ) : ∃ C ≥ (0 : ℝ), ∀ a, |u (a,t)-a| ≤ C*|t-t₀| := by
    let R := |t-t₀|+1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨C,hC⟩ := hb R hR
    have h₀ : t₀ ∈ Icc (t₀-R) (t₀+R) := ⟨by linarith,by linarith⟩
    have ht : t ∈ Icc (t₀-R) (t₀+R) :=
      ⟨by dsimp [R]; linarith only [neg_abs_le (t-t₀)],
        by dsimp [R]; linarith only [le_abs_self (t-t₀)]⟩
    refine ⟨C,(abs_nonneg _).trans (hC t₀ h₀ s),fun a => ?_⟩
    have hh := (convex_Icc (t₀-R) (t₀+R)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hode a z).differentiableAt)
      (fun z hz => by rw [(hode a z).deriv,Real.norm_eq_abs]; exact hC z hz _) h₀ ht
    simpa only [Real.norm_eq_abs,hinit] using hh
  have hsur (t : ℝ) : Surjective (fun s => u (s,t)) := by
    obtain ⟨C,hC,hD⟩ := hd 0 t
    intro y
    let a := y - C*|t-t₀|
    let b := y + C*|t-t₀|
    have h := mul_nonneg hC (abs_nonneg (t-t₀))
    have h₁ := (abs_le.mp (hD a)).2
    have h₂ := (abs_le.mp (hD b)).1
    have hc : ContinuousOn (fun s => u (s,t)) (Icc a b) :=
      (hU.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show a ≤ b by dsimp [a,b]; linarith) hc
      (show y ∈ Icc (u (a,t)) (u (b,t)) from
        ⟨by dsimp [a] at h₁; linarith,by dsimp [b] at h₂; linarith⟩)
    exact ⟨s,hs⟩
  have hbij : Bijective (rayStamp u) := by
    constructor
    · intro p q hp
      have ht := congrArg Prod.snd hp
      change p.2 = q.2 at ht
      have h := congrArg Prod.fst hp
      change u (p.1,p.2) = u (q.1,q.2) at h
      rw [← ht] at h
      exact Prod.ext ((hm p.2).injective h) ht
    · intro p
      obtain ⟨s,hs⟩ := hsur p.2 p.1
      exact ⟨(s,p.2),Prod.ext hs rfl⟩
  let v := invFunOn (rayStamp u) univ
  have hv (p : Plane) : v (rayStamp u p) = p := hbij.1.injOn.leftInvOn_invFunOn (mem_univ p)
  have hv' (p : Plane) : rayStamp u (v p) = p := by
    obtain ⟨q,rfl⟩ := hbij.2 p
    rw [hv]
  have hvs : ContDiff ℝ ∞ v := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    obtain ⟨q,rfl⟩ := hbij.2 p
    exact rayStamp_inverse_smooth univ_mem hbij.1.injOn hU.contDiffAt (Real.exp_pos _).ne' (hlabel q.1 q.2)
  let label (p : Plane) := (v (p.2,p.1)).1
  have hLs : ContDiff ℝ ∞ label := (hvs.comp (contDiff_snd.prodMk contDiff_fst)).fst
  have hL (s t : ℝ) : label (t,u (s,t)) = s := congrArg Prod.fst (hv (s,t))
  refine ⟨u,label,hU,hLs,hinit,hode,hL,fun p => ?_⟩
  have htime : (v (p.2,p.1)).2 = p.1 := congrArg Prod.snd (hv' (p.2,p.1))
  have hspace : u (label p,p.1) = p.2 := by
    have he : (label p,p.1) = v (p.2,p.1) := Prod.ext rfl htime.symm
    rw [he]
    exact congrArg Prod.fst (hv' (p.2,p.1))
  have hFD := (hLs.differentiable (by simp) p).hasFDerivAt
  have hVert : HasDerivAt (fun y : ℝ => (p.1,y)) ((0,1) : Plane) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  have hry := hFD.comp_hasDerivAt p.2 hVert
  change HasDerivAt (fun y => label (p.1,y)) (dr label p) p.2 at hry
  have hc := hry.comp_of_eq (label p) (hlabel (label p) p.1) hspace.symm
  have he := hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hL s p.1).symm)
  have hmul := he.unique (hasDerivAt_id' (label p))
  have hpos : 0 < dr label p := by
    have hE : 0 < rayLabelRate f u (label p) p.1 t₀ := Real.exp_pos _
    by_contra! hbad
    have hm := mul_nonpos_of_nonpos_of_nonneg hbad hE.le
    rw [hmul] at hm
    norm_num at hm
  have hz := (hasDerivAt_id' p.1).prodMk (hode (label p) p.1)
  rw [hspace] at hz
  have hpath : HasDerivAt (fun z => label (z,u (label p,z)))
      (fderiv ℝ label p (1,f p)) p.1 := hFD.comp_hasDerivAt_of_eq p.1 hz (Prod.ext rfl hspace.symm)
  have hz₀ := (hpath.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hL (label p) t).symm)).unique
    (hasDerivAt_const p.1 (label p))
  have hvect : ((1,f p) : Plane) = (1,0) + f p • ((0,1) : Plane) := by ext <;> simp
  rw [hvect,map_add,map_smul,smul_eq_mul] at hz₀
  exact ⟨hspace,hpos,hz₀⟩

end QG.Scalar.Barriers
