import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.Scalar.Measurements.NullFaces.Charts.SeedJointAffineCoefficient

/-! Jointly chosen signed incoming charts on a common temporal collar. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restrict the raw read chart to a prescribed signed interval whose
compact enlargement lies in the same inverse chart at clock label zero. -/
theorem seedIncoming_readFixedChart {p : X} {tip rim b : ℝ} (hRim : 0 < rim)
    {ρ : (X × ℝ) × ℝ → ℝ} {ψ v : X × ℝ × ℝ → ℝ}
    {O : Set (X × ℝ × ℝ)} {B : Set ((X × ℝ) × ℝ)} (hρ : ContDiffOn ℝ ∞ ρ B)
    (hInit : ∀ a : X × ℝ, (a,0) ∈ B → ρ (a,0) = 0)
    (hODE : ∀ a ∈ B, (a.1.1,a.1.2-a.2,ρ a) ∈ O ∧
      HasDerivAt (fun s => ρ (a.1,s)) (v (a.1.1,a.1.2-a.2,ρ a)) a.2)
    (F H : OpenPartialHomeomorph ((X × ℝ) × ℝ) ((X × ℝ) × ℝ))
    (hF : ∀ a, F a = (a.1,seedIncoming_radius ρ a))
    (hB : H.source ⊆ B)
    (hFSource : ∀ a ∈ H.source, ((a.1.1,a.1.2-a.2),a.1.2) ∈ F.source)
    (hH : ∀ a, H a = (a.1,ψ (a.1.1,a.1.2-a.2,ρ a)^2 * ρ a))
    (hHSmooth : ContDiffOn ℝ ∞ H.symm H.target)
    (hInv : ∀ a ∈ H.target, ∃ d > 0, HasDerivAt (fun r => a.1.2-(H.symm (a.1,r)).2) (-d⁻¹) a.2)
    {S K : Set ℝ} (hS : IsOpen S) (hK : IsCompact K) (hSK : S ⊆ K) (hArc : Icc 0 rim ⊆ S)
    (hTarget : ∀ r ∈ K, ((p,tip),r) ∈ H.target)
    (hAxis : ((p,tip),0) ∈ H.source) (hRimEnd : H.symm ((p,tip),rim) = ((p,tip),tip))
    (hHit : ρ ((p,tip),tip) = b)
    {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (hU₀₀ : 0 ∈ U₀)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ ∞ T U₀) (hT₀ : T 0 = tip) (hTI : InjOn T U₀) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ U₀ ∧
      let inv (a : ℝ × ℝ) := H.symm ((p,T a.1),a.2)
      let q (a : ℝ × ℝ) := ((inv a).1.2-(inv a).2,ρ (inv a))
      ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧
        (∀ u ∈ U, q (u,0) = (T u,0)) ∧ q (0,rim) = (0,b) ∧
        ∀ a ∈ U ×ˢ S, (p,(q a).1,(q a).2) ∈ O ∧ ψ (p,(q a).1,(q a).2)^2 * (q a).2 = a.2 ∧
          (0 < a.2 → 0 < (q a).2) ∧ ∃ d > 0,
          HasDerivAt (fun r => q (a.1,r)) (-d,v (p,(q a).1,(q a).2)*d) a.2 := by
  let arg (a : ℝ × ℝ) : (X × ℝ) × ℝ := ((p,T a.1),a.2)
  let axisArg (u : ℝ) : (X × ℝ) × ℝ := ((p,T u),0)
  have hAxisArg : ContDiffOn ℝ ∞ axisArg U₀ :=
    (contDiffOn_const.prodMk hT).prodMk contDiffOn_const
  let U₁ := U₀ ∩ axisArg ⁻¹' H.source
  have hU₁ : IsOpen U₁ := hAxisArg.continuousOn.isOpen_inter_preimage hU₀ H.open_source
  have hU₁₀ : (0 : ℝ) ∈ U₁ := ⟨hU₀₀,by simpa [axisArg,hT₀] using hAxis⟩
  have hArg : ContDiffOn ℝ ∞ arg (U₁ ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_const.prodMk (hT.comp contDiffOn_fst (fun _ h => h.1.1))).prodMk contDiffOn_snd
  let V := (U₁ ×ˢ (univ : Set ℝ)) ∩ arg ⁻¹' H.target
  have hV : IsOpen V := hArg.continuousOn.isOpen_inter_preimage (hU₁.prod isOpen_univ) H.open_target
  have hCore : ({0} : Set ℝ) ×ˢ K ⊆ V := by
    rintro ⟨u,r⟩ ⟨hu,hr⟩
    change u = 0 at hu
    subst u
    exact ⟨⟨hU₁₀,mem_univ r⟩,by simpa [arg,hT₀] using hTarget r hr⟩
  obtain ⟨U,S',hU,_,h0U,hRS,hBox'⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hCore
  have hBox : U ×ˢ S ⊆ V := fun _ ha => hBox' ⟨ha.1,hRS (hSK ha.2)⟩
  have hU0 : (0 : ℝ) ∈ U := h0U rfl
  have hS0 : (0 : ℝ) ∈ S := hArc ⟨le_rfl,hRim.le⟩
  have hUsub (u : ℝ) (hu : u ∈ U) : u ∈ U₁ :=
    (hBox (show (u,(0 : ℝ)) ∈ U ×ˢ S from ⟨hu,hS0⟩)).1.1
  let inv (a : ℝ × ℝ) := H.symm (arg a)
  let q (a : ℝ × ℝ) := ((inv a).1.2-(inv a).2,ρ (inv a))
  have hIn (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : inv a ∈ H.source := H.map_target (hBox ha).2
  have hMap (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) :
      ((inv a).1,ψ ((inv a).1.1,(q a).1,(q a).2)^2 * (q a).2) = arg a :=
    (hH (inv a)).symm.trans (H.right_inv (hBox ha).2)
  have hP (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : (inv a).1 = (p,T a.1) :=
    (Prod.mk.inj (hMap a ha)).1
  have hArea (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : ψ (p,(q a).1,(q a).2)^2 * (q a).2 = a.2 := by
    have hr := (Prod.mk.inj (hMap a ha)).2
    rwa [hP a ha] at hr
  have hInvC : ContDiffOn ℝ ∞ inv (U ×ˢ S) :=
    hHSmooth.comp (hArg.mono fun a ha => (hBox ha).1) (fun a ha => (hBox ha).2)
  have hq : ContDiffOn ℝ ∞ q (U ×ˢ S) :=
    (hInvC.fst.snd.sub hInvC.snd).prodMk (hρ.comp hInvC (fun a ha => hB (hIn a ha)))
  refine ⟨U,hU,hU0,fun u hu => (hUsub u hu).1,hq,?_,?_,?_,?_⟩
  · intro a ha a' ha' he
    change q a = q a' at he
    let rearrange (z : (X × ℝ) × ℝ) := ((z.1.1,z.1.2-z.2),z.1.2)
    have hFq (s : ℝ × ℝ) (hs : s ∈ U ×ˢ S) :
        F (rearrange (inv s)) = ((p,(q s).1),(q s).2) := by
      rw [hF]
      simp only [rearrange,seedIncoming_radius,sub_sub_cancel]
      change (((inv s).1.1,(q s).1),(q s).2) = ((p,(q s).1),(q s).2)
      rw [show (inv s).1.1 = p from congrArg Prod.fst (hP s hs)]
    have hInvEq := F.injOn (hFSource _ (hIn a ha)) (hFSource _ (hIn a' ha')) <|
      (hFq a ha).trans ((congrArg (fun w : ℝ × ℝ => ((p,w.1),w.2)) he).trans (hFq a' ha').symm)
    have hTEq : T a.1 = T a'.1 := by
      have ht := congrArg Prod.snd hInvEq
      change (inv a).1.2 = (inv a').1.2 at ht
      rw [hP a ha,hP a' ha'] at ht
      exact ht
    have hrEq : a.2 = a'.2 := by
      rw [← hArea a ha,← hArea a' ha',he]
    exact Prod.ext (hTI (hUsub _ ha.1).1 (hUsub _ ha'.1).1 hTEq) hrEq
  · intro u hu
    have hSource := (hUsub u hu).2
    have hZero : ρ (axisArg u) = 0 := hInit (p,T u) (hB hSource)
    have he : H (axisArg u) = axisArg u := by rw [hH,hZero]; simp [axisArg]
    have hi : inv (u,0) = axisArg u := by
      change H.symm (axisArg u) = axisArg u
      exact (congrArg H.symm he).symm.trans (H.left_inv hSource)
    change q (u,0) = (T u,0)
    simp only [q,hi,hZero,axisArg,sub_zero]
  · have hi : inv (0,rim) = ((p,tip),tip) := by simpa [inv,arg,hT₀] using hRimEnd
    change q (0,rim) = (0,b)
    simp only [q,hi,sub_self,hHit]
  · intro a ha
    have hSeed : (inv a).1.1 = p := congrArg Prod.fst (hP a ha)
    have hState : ((inv a).1.1,(inv a).1.2-(inv a).2,ρ (inv a)) = (p,(q a).1,(q a).2) :=
      Prod.ext hSeed rfl
    have hSol := hODE _ (hB (hIn a ha))
    rw [hState] at hSol
    refine ⟨hSol.1,hArea a ha,fun h => ?_,?_⟩
    · by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
        ((hArea a ha).symm ▸ ‹0 < a.2›)
    obtain ⟨d,hd,hDate⟩ := hInv _ (hBox ha).2
    let s (r : ℝ) := (H.symm ((p,T a.1),r)).2
    change HasDerivAt (fun r => T a.1-s r) (-d⁻¹) a.2 at hDate
    have hs : HasDerivAt s d⁻¹ a.2 := by
      have hh := hDate.const_sub (T a.1)
      simpa only [sub_sub_cancel,neg_neg] using hh
    have hRay := hSol.2
    rw [hP a ha] at hRay
    change HasDerivAt (fun r => ρ ((p,T a.1),r)) (v (p,(q a).1,(q a).2)) (s a.2) at hRay
    have hRad := hRay.comp a.2 hs
    have hBoth := hDate.prodMk hRad
    refine ⟨d⁻¹, inv_pos.mpr hd,hBoth.congr_of_eventuallyEq ?_⟩
    filter_upwards [hS.mem_nhds ha.2] with r hr
    have hp := hP (a.1,r) ⟨ha.1,hr⟩
    symm
    change (T a.1 - s r,ρ ((p,T a.1),s r)) = q (a.1,r)
    change (inv (a.1,r)).1 = (p,T a.1) at hp
    exact Prod.ext (congrArg (fun t => t-s r) (congrArg Prod.snd hp).symm)
      (congrArg (fun x => ρ (x,s r)) hp.symm)


/-- The same elapsed characteristic and inverse charts give every
positive-rim raw chart and its jointly smooth signed marked graph. -/
theorem seedIncoming_jointRawTube [FiniteDimensional ℝ X]
    {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {p₀ : X} (h₀ : (p₀,0,0) ∈ O)
    (ψ α β : X × ℝ × ℝ → ℝ) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hψPos : ∀ a ∈ O, 0 < ψ a) (hαPos : ∀ a ∈ O, 0 < α a) (hβ₀ : β (p₀,0,0) = 0) :
    let v (a : X × ℝ × ℝ) := α a / ψ a^2 + β a
    ∃ k₀ > (0 : ℝ), ∃ ε > 0, ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧
      ∃ R σ : ((X × ℝ) × ℝ) → ℝ,
        let J := Ioo (-ε) ε
        let P := ball (p₀,(0 : ℝ)) ε
        ContDiffOn ℝ ∞ R (P ×ˢ J) ∧ ContDiffOn ℝ ∞ σ (P ×ˢ J) ∧
        ∀ z ∈ P, 0 < z.2 →
          ∃ tip > 0, ∃ rim > 0, rim = ψ (z.1,0,z.2)^2 * z.2 ∧ Icc 0 rim ⊆ S ∧
            ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ T : ℝ → ℝ, ∃ q : ℝ × ℝ → ℝ × ℝ,
              ContDiffOn ℝ ∞ T U ∧ T 0 = tip ∧
              (∀ u ∈ U, q (u,0) = (T u,0) ∧ -(∫ s in tip..T u, α (z.1,s,0)) = u ∧
                HasDerivAt T (-(α (z.1,T u,0))⁻¹) u) ∧
              ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧ q (0,rim) = (0,z.2) ∧
              (∀ a ∈ U ×ˢ S, (z.1,(q a).1,(q a).2) ∈ O ∧
                0 < v (z.1,(q a).1,(q a).2) ∧
                ψ (z.1,(q a).1,(q a).2)^2 * (q a).2 = a.2 ∧
                (0 < a.2 → 0 < (q a).2) ∧ ∃ d > 0,
                HasDerivAt (fun r => q (a.1,r)) (-d,v (z.1,(q a).1,(q a).2)*d) a.2) ∧
              (∀ r ∈ Icc 0 rim, k₀ ≤ seedUpper_k
                (fun a => ψ (z.1,a.1,a.2)) (fun a => α (z.1,a.1,a.2))
                (fun a => β (z.1,a.1,a.2)) q (0,r)) ∧
              R (z,0) = z.2 ∧ σ (z,0) = rim ∧
              ∀ t ∈ J, σ (z,t) ∈ S ∧ q (0,σ (z,t)) = (t,R (z,t)) ∧
                HasDerivAt (fun u => R (z,u)) (-v (z.1,t,R (z,t))) t := by
  dsimp only
  let v (a : X × ℝ × ℝ) := α a / ψ a^2 + β a
  have hv : ContDiffOn ℝ ∞ v O :=
    (hα.div (hψ.pow 2) (fun a ha => pow_ne_zero 2 (hψPos a ha).ne')).add hβ
  have hv₀ : 0 < v (p₀,0,0) := by
    simp only [v,hβ₀,add_zero]
    exact div_pos (hαPos _ h₀) (sq_pos_of_pos (hψPos _ h₀))
  let V := O ∩ v ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hv.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨d,hd,ρ,hρ,hInit,hODE⟩ := seedIncoming_signedFamily hV
    (hv.mono inter_subset_left) (show (p₀,0,0) ∈ V from ⟨h₀,hv₀⟩)
  let B := (ball p₀ d ×ˢ Ioo (-d) d) ×ˢ Ioo (-d) d
  have hZero : (0 : ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr hd,hd⟩
  have hBase : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ B := ⟨⟨mem_ball_self hd,hZero⟩,hZero⟩
  have hρ₀ : ρ ((p₀,0),0) = 0 := hInit _ hBase.1
  have hD₀ : HasDerivAt (fun s => ρ ((p₀,0),s)) (v (p₀,0,0)) 0 := by
    simpa only [sub_zero,hρ₀] using (hODE _ hBase.1 _ hZero).2
  obtain ⟨F,hF₀,_,hF,hFC,hFDer⟩ := seedIncoming_coordinateChart hd hv₀ hρ hInit hD₀
  let reframe (a : (X × ℝ) × ℝ) : (X × ℝ) × ℝ := ((a.1.1,a.1.2-a.2),a.1.2)
  have hReframe : Continuous reframe := by unfold reframe; fun_prop
  obtain ⟨H,hH₀,hHSub,hH,hHC,hHDer⟩ := seedIncoming_arealChart
    (hψ.mono inter_subset_left : ContDiffOn ℝ ∞ ψ V) (hψPos _ h₀).ne'
    hv₀ hd hρ hInit hODE (F.open_source.preimage hReframe)
    (show ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ reframe ⁻¹' F.source by simpa [reframe] using hF₀)
  have hψ₀ : ContinuousAt ψ (p₀,0,0) := (hψ.contDiffAt (hO.mem_nhds h₀)).continuousAt
  have hRims := seedIncoming_markedRim hd hInit hψ₀ (hψPos _ h₀).ne' F H hF₀ hH₀ hF hH hFDer
  let equator (z : X × ℝ) : (X × ℝ) × ℝ := ((z.1,0),z.2)
  let tipOf (z : X × ℝ) := (F.symm (equator z)).2
  have hFT : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ F.target := by
    have h := F.map_source hF₀
    rwa [hF,seedIncoming_radius,sub_zero,hρ₀] at h
  have hHT : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ H.target := by
    have h := H.map_source hH₀
    rw [hH] at h
    change ((p₀,(0 : ℝ)),ψ (p₀,0-0,ρ ((p₀,0),0))^2 * ρ ((p₀,0),0)) ∈ H.target at h
    simpa only [hρ₀,mul_zero] using h
  have hTip₀ : tipOf (p₀,0) = 0 := by
    have h := F.left_inv hF₀
    rw [hF,seedIncoming_radius,sub_zero,hρ₀] at h
    exact congrArg Prod.snd h
  let Q := equator ⁻¹' F.target
  have hEqC : ContDiff ℝ ∞ equator := by unfold equator; fun_prop
  have hQ : IsOpen Q := F.open_target.preimage hEqC.continuous
  have hQ₀ : (p₀,0) ∈ Q := hFT
  have hTip : ContDiffOn ℝ ∞ tipOf Q :=
    (hFC.comp hEqC.contDiffOn (fun _ ha => ha)).snd
  let arg (y : (X × ℝ) × ℝ) : (X × ℝ) × ℝ :=
    ((y.1.1,tipOf y.1),tipOf y.1-y.2)
  let L := (Q ×ˢ (univ : Set ℝ)) ∩ arg ⁻¹' H.source
  have hTip' : ContDiffOn ℝ ∞ (fun y : (X × ℝ) × ℝ => tipOf y.1) (Q ×ˢ univ) :=
    hTip.comp contDiffOn_fst (fun _ ha => ha.1)
  have hArg : ContDiffOn ℝ ∞ arg (Q ×ˢ univ) :=
    (contDiffOn_fst.fst.prodMk hTip').prodMk (hTip'.sub contDiffOn_snd)
  have hL : IsOpen L :=
    hArg.continuousOn.isOpen_inter_preimage (hQ.prod isOpen_univ) H.open_source
  have hL₀ : ((p₀,0),0) ∈ L := by
    refine ⟨⟨hQ₀,mem_univ _⟩,?_⟩
    simpa [arg,hTip₀] using hH₀
  let R (y : (X × ℝ) × ℝ) := ρ (arg y)
  let σ (y : (X × ℝ) × ℝ) := ψ (y.1.1,y.2,R y)^2 * R y
  have hR : ContDiffOn ℝ ∞ R L :=
    hρ.comp (hArg.mono inter_subset_left) (fun _ ha => (hHSub ha.2).1)
  have hState (y : (X × ℝ) × ℝ) (hy : y ∈ L) : (y.1.1,y.2,R y) ∈ V := by
    have h := (hHSub hy.2).1
    simpa only [arg,R,sub_sub_cancel] using (hODE _ h.1 _ h.2).1
  have hσ : ContDiffOn ℝ ∞ σ L := by
    have hΨ := hψ.comp (contDiffOn_fst.fst.prodMk (contDiffOn_snd.prodMk hR))
      (fun y hy => (hState y hy).1)
    exact (hΨ.pow 2).mul hR
  have hσ₀ : σ ((p₀,0),0) = 0 := by simp [σ,R,arg,hTip₀,hρ₀]
  let chart (a : (X × ℝ) × ℝ) : ℝ × ℝ :=
    ((H.symm a).1.2-(H.symm a).2,ρ (H.symm a))
  have hChart : ContDiffOn ℝ ∞ chart H.target := by
    exact (hHC.fst.snd.sub hHC.snd).prodMk
      (hρ.comp hHC (fun a ha => (hHSub (H.map_target ha)).1))
  let centralOf (a : (X × ℝ) × ℝ) : X × ℝ × ℝ := (a.1.1,a.1.2,0)
  have hCentralOf : Continuous centralOf :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_const)
  let domain := H.target ∩ centralOf ⁻¹' O
  have hDomain : IsOpen domain := H.open_target.inter (hO.preimage hCentralOf)
  have hDomain₀ : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ domain := ⟨hHT,h₀⟩
  let coeff := seedJointAffineCoefficient ψ α β chart
  have hCoeffC : ContinuousOn coeff domain := by
    apply seedJointAffineCoefficient_continuous hDomain ((hChart.of_le (by simp)).mono inter_subset_left)
      hψ.continuousOn hα.continuousOn hβ.continuousOn
      (fun a ha => (hψPos a ha).ne') (fun a ha => (hαPos a ha).ne')
    · intro a ha
      have hInv := (hHSub (H.map_target ha.1)).1
      have hOriginal := (hODE _ hInv.1 _ hInv.2).1.1
      change (a.1.1,(H.symm a).1.2-(H.symm a).2,ρ (H.symm a)) ∈ O
      rw [← (hHDer a ha.1).1]
      exact hOriginal
    · exact fun a ha => ha.2
  have hEq (t : ℝ) (ht : ((p₀,t),(0 : ℝ)) ∈ H.source) : chart ((p₀,t),0) = (t,0) := by
    have hInit' := hInit (p₀,t) (hHSub ht).1.1
    have hw := H.left_inv ht
    rw [hH] at hw
    change H.symm ((p₀,t),ψ (p₀,t-0,ρ ((p₀,t),0))^2 * ρ ((p₀,t),0)) = ((p₀,t),0) at hw
    simp only [hInit',mul_zero] at hw
    simp only [chart,hw,sub_zero,hInit']
  have hAxisEq : (fun t : ℝ => chart ((p₀,t),0)) =ᶠ[𝓝 0] (fun t => (t,0)) := by
    have hLine : Continuous (fun t : ℝ => ((p₀,t),(0 : ℝ))) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    filter_upwards [hLine.continuousAt.preimage_mem_nhds
      (H.open_source.mem_nhds hH₀)] with t ht
    exact hEq t ht
  have hAtZero : DifferentiableAt ℝ chart ((p₀,0),0) :=
    (hChart.contDiffAt (H.open_target.mem_nhds hHT)).differentiableAt (by simp)
  obtain ⟨_,_,d',hd',_,hD⟩ := hHDer ((p₀,0),0) hHT
  have hRadial : HasDerivAt (fun r => (chart ((p₀,0),r)).1) (-d'⁻¹) 0 := by
    apply hD.congr_of_eventuallyEq
    have hLine : Continuous (fun r : ℝ => ((p₀,(0 : ℝ)),r)) := continuous_const.prodMk continuous_id
    filter_upwards [hLine.continuousAt.preimage_mem_nhds
      (H.open_target.mem_nhds hHT)] with r hr
    change (H.symm ((p₀,0),r)).1.2 - (H.symm ((p₀,0),r)).2 =
      0 - (H.symm ((p₀,0),r)).2
    rw [(hHDer _ hr).1]
  have hCoeff₀ : 0 < coeff ((p₀,0),0) :=
    seedJointAffineCoefficient_pos (hψPos _ h₀) (hαPos _ h₀) hβ₀ hAtZero hAxisEq
      (inv_pos.mpr hd') hRadial
  let k₀ := coeff ((p₀,0),0) / 2
  have hk₀ : 0 < k₀ := half_pos hCoeff₀
  have hGood : IsOpen (domain ∩ coeff ⁻¹' Ioi k₀) :=
    hCoeffC.isOpen_inter_preimage hDomain isOpen_Ioi
  obtain ⟨δ,hδ,hTarget⟩ := Metric.mem_nhds_iff.mp
    (hGood.mem_nhds ⟨hDomain₀,half_lt_self hCoeff₀⟩)

  let S := Ioo (-(δ/2)) (δ/2)
  let K := Icc (-(δ/2)) (δ/2)
  have hσNear : ∀ᶠ y in 𝓝 ((p₀,0),0), σ y ∈ S := by
    apply ((hσ.contDiffAt (hL.mem_nhds hL₀)).continuousAt).preimage_mem_nhds
    rw [hσ₀]
    exact isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hTipNear : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), (z.1,tipOf z) ∈ ball (p₀,0) δ :=
    (continuousAt_fst.prodMk ((hTip.contDiffAt (hQ.mem_nhds hQ₀)).continuousAt)).preimage_mem_nhds
      (by rw [hTip₀]; exact ball_mem_nhds _ hδ)
  have hDatesNear : ∀ᶠ y : (X × ℝ) × ℝ in 𝓝 ((p₀,0),0),
      y ∈ L ∧ σ y ∈ S ∧ (y.1.1,tipOf y.1) ∈ ball (p₀,0) δ := by
    filter_upwards [hL.mem_nhds hL₀,hσNear,continuous_fst.continuousAt.tendsto.eventually hTipNear]
      with _ h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨ε₁,hε₁,hNear⟩ := Metric.eventually_nhds_iff.mp hDatesNear
  obtain ⟨ε₂,hε₂,hM⟩ := Metric.eventually_nhds_iff.mp hRims
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  let J := Ioo (-ε) ε
  let P := ball (p₀,(0 : ℝ)) ε
  have hNear' (y : (X × ℝ) × ℝ) (hy : y ∈ P ×ˢ J) :
      y ∈ L ∧ σ y ∈ S ∧ (y.1.1,tipOf y.1) ∈ ball (p₀,0) δ := by
    apply hNear
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_ball.mp hy.1).trans_le (min_le_left _ _),
      (by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr hy.2 :
        dist y.2 (0 : ℝ) < ε).trans_le (min_le_left _ _)⟩
  refine ⟨k₀,hk₀,ε,hε,S,isOpen_Ioo,convex_Ioo _ _,R,σ,
    hR.mono (fun y hy => (hNear' y hy).1),hσ.mono (fun y hy => (hNear' y hy).1),?_⟩
  intro z hz hb
  let tip := tipOf z
  let rim := ψ (z.1,0,z.2)^2 * z.2
  obtain ⟨hTipPos,hRim,⟨_,hEnd⟩,⟨hAxisTar,hAxisEq⟩,hHit⟩ :=
    hM ((mem_ball.mp hz).trans_le (min_le_right _ _)) hb
  have hAt₀ : (z,(0 : ℝ)) ∈ P ×ˢ J := ⟨hz,neg_lt_zero.mpr hε,hε⟩
  have hR₀ : R (z,0) = z.2 := by simpa only [R,arg,sub_zero,tip] using hHit
  have hRim₀ : σ (z,0) = rim := by simp only [σ,rim,hR₀]
  have hTipNear' : (z.1,tip) ∈ ball (p₀,0) δ := (hNear' (z,0) hAt₀).2.2
  have hRimNear : rim ∈ S := hRim₀ ▸ (hNear' (z,0) hAt₀).2.1
  have hArc : Icc 0 rim ⊆ S := fun _ hr =>
    ⟨(by linarith : -(δ/2) < (0 : ℝ)).trans_le hr.1,hr.2.trans_lt hRimNear.2⟩
  have hTargetFull (r : ℝ) (hr : r ∈ K) :
      ((z.1,tip),r) ∈ domain ∩ coeff ⁻¹' Ioi k₀ := by
    apply hTarget
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hTipNear',(abs_le.mpr hr).trans_lt (by linarith)⟩
  have hTarget' (r : ℝ) (hr : r ∈ K) : ((z.1,tip),r) ∈ H.target :=
    (hTargetFull r hr).1.1
  have hAxis : ((z.1,tip),0) ∈ H.source := hAxisEq ▸ H.map_target hAxisTar
  have hAxisB := (hHSub hAxis).1
  have hAxisV : (z.1,tip,0) ∈ V := by
    simpa only [sub_zero,hInit _ hAxisB.1] using (hODE _ hAxisB.1 _ hAxisB.2).1
  let central (t : ℝ) := (z.1,t,(0 : ℝ))
  have hCent : ContDiff ℝ ∞ central := by unfold central; fun_prop
  obtain ⟨l,h,hTipInt,hInt⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hV.preimage hCent.continuous).mem_nhds hAxisV)
  obtain ⟨U₀,hU₀,hU₀₀,T,hT,hT₀,hClock⟩ := seedIncoming_properTime hTipInt
    ((hα.mono inter_subset_left : ContDiffOn ℝ ∞ α V).comp hCent.contDiffOn hInt)
    (fun t ht => hαPos _ (hInt ht).1)
  have hTI : InjOn T U₀ := by
    intro u hu u' hu' he
    rw [← (hClock u hu).2.1,← (hClock u' hu').2.1,he]
  obtain ⟨U,hU,hUzero,hUin,hq,hqInj,hqAxis,hqRim,hqLaw⟩ :=
    seedIncoming_readFixedChart hRim hρ (fun a ha => hInit a ha.1)
      (fun a ha => hODE a.1 ha.1 a.2 ha.2) F H hF
      (hHSub.trans inter_subset_left) (fun a ha => (hHSub ha).2) hH hHC
      (fun a ha => by
        obtain ⟨_,_,d,hd,hD⟩ := hHDer a ha
        exact ⟨d,hd,hD.2⟩)
      isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hArc hTarget' hAxis hEnd hHit
      hU₀ hU₀₀ hT hT₀ hTI
  let q (a : ℝ × ℝ) : ℝ × ℝ :=
    let inv := H.symm ((z.1,T a.1),a.2)
    (inv.1.2-inv.2,ρ inv)
  refine ⟨tip,hTipPos,rim,hRim,rfl,hArc,U,hU,hUzero,T,q,hT.mono hUin,hT₀,
    fun u hu => ⟨hqAxis u hu,(hClock u (hUin hu)).2⟩,hq,hqInj,hqRim,?_,?_,hR₀,hRim₀,?_⟩
  · intro a ha
    exact ⟨(hqLaw a ha).1.1,(hqLaw a ha).1.2,(hqLaw a ha).2⟩
  · intro r hr
    have hChosen := hTargetFull r (Ioo_subset_Icc_self (hArc hr))
    have hClock₀ : HasDerivAt T (-(α (z.1,tip,0))⁻¹) 0 := by
      rw [← hT₀]
      exact (hClock 0 hU₀₀).2.2
    rw [show seedUpper_k (fun a => ψ (z.1,a.1,a.2)) (fun a => α (z.1,a.1,a.2))
        (fun a => β (z.1,a.1,a.2)) q (0,r) = coeff ((z.1,tip),r) by
      exact seedJointAffineCoefficient_eq hClock₀ hT₀
        ((hChart.contDiffAt (H.open_target.mem_nhds hChosen.1.1)).differentiableAt (by simp))]
    exact (show k₀ < coeff ((z.1,tip),r) from hChosen.2).le
  · intro t ht
    obtain ⟨hArgT,hσT,_⟩ := hNear' (z,t) ⟨hz,ht⟩
    have hMap : H (arg (z,t)) = ((z.1,T 0),σ (z,t)) := by
      simp only [hH,arg,hT₀,tip,σ,R,sub_sub_cancel]
    have hInv : H.symm ((z.1,T 0),σ (z,t)) = arg (z,t) :=
      (congrArg H.symm hMap).symm.trans (H.left_inv hArgT.2)
    have hEq : q (0,σ (z,t)) = (t,R (z,t)) := by
      simp only [q,hInv,arg,R,sub_sub_cancel]
    refine ⟨hσT,hEq,?_⟩
    have hIn := (hHSub hArgT.2).1
    have hRay := (hODE _ hIn.1 _ hIn.2).2
    have hComp := hRay.comp t ((hasDerivAt_id' t).const_sub (tipOf z))
    change HasDerivAt (fun u => R (z,u))
      (v (z.1,tipOf z-(tipOf z-t),R (z,t)) * (-1)) t at hComp
    rwa [sub_sub_cancel,mul_neg,mul_one] at hComp

end QG.Scalar.Laboratory
