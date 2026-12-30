import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointRestriction

noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry
open private jointPolarRadiusGuard jointPolarWeighted_eq
  from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointRestriction
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Retain a single signed chart in seed amplitude, tip date, and areal
radius before selecting local observer proper time. -/
structure SeedPolarJointChart (O : Set (X × ℝ × ℝ)) (P : Set (X × ℝ)) (p₀ : X) where
  domain : Set ((X × ℝ) × ℝ)
  chart : (X × ℝ) × ℝ → ℝ × ℝ
  tip : X × ℝ → ℝ
  open_domain : IsOpen domain
  reference : ((p₀,0),0) ∈ domain
  chart_smooth : ContDiffOn ℝ ∞ chart domain
  tip_smooth : ContDiffOn ℝ ∞ tip P
  tip_zero : tip (p₀,0) = 0
  states : MapsTo (fun a => (a.1.1,(chart a).1,(chart a).2)) domain O
  axis_eq : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), chart (z,0) = (z.2,0)
  axis_states : MapsTo (fun a => (a.1.1,a.1.2,0)) domain O

/-- The same elapsed characteristic and inverse charts give every
positive-rim raw chart and its jointly smooth signed marked graph. -/
theorem seedIncoming_jointRawPolarTube [FiniteDimensional ℝ X]
    {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {p₀ : X} (h₀ : (p₀,0,0) ∈ O)
    (ψ α β : X × ℝ × ℝ → ℝ) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (γ : ℝ) (f : X × ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f O)
    (hψPos : ∀ a ∈ O, 0 < ψ a) (hαPos : ∀ a ∈ O, 0 < α a) (hβ₀ : β (p₀,0,0) = 0) :
    let v (a : X × ℝ × ℝ) := α a / ψ a^2 + β a
    ∃ k₀ > (0 : ℝ), ∃ ε > 0, ∃ S : Set ℝ, IsOpen S ∧ Convex ℝ S ∧
      ∃ R σ : ((X × ℝ) × ℝ) → ℝ,
        let J := Ioo (-ε) ε
        let P := ball (p₀,(0 : ℝ)) ε
        ContDiffOn ℝ ∞ R (P ×ˢ J) ∧ ContDiffOn ℝ ∞ σ (P ×ˢ J) ∧
        ∃ C : SeedPolarJointChart O P p₀,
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
                (fun a => β (z.1,a.1,a.2)) q (0,r) ∧
                |seedUpper_k (fun a => ψ (z.1,a.1,a.2)) (fun a => α (z.1,a.1,a.2))
                    (fun a => β (z.1,a.1,a.2)) q (0,r) -
                  seedUpper_k (fun a => ψ (z.1,a.1,a.2)) (fun a => α (z.1,a.1,a.2))
                    (fun a => β (z.1,a.1,a.2)) q (0,0)| ≤ 1/8 ∧
                let Φ : ℝ × ℝ → ℝ := fun a => f (z.1,(q a).1,(q a).2)
                SeedPolarScalarSmall γ
                  (r * deriv (fun s => Φ (0,s)) r) (r * deriv (fun s => Φ (s,r)) 0)) ∧
              R (z,0) = z.2 ∧ σ (z,0) = rim ∧
              tip = C.tip z ∧ q = (fun a => C.chart ((z.1,T a.1),a.2)) ∧
              (∀ r ∈ S, ((z.1,tip),r) ∈ C.domain) ∧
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
  have hProfile : MapsTo (fun a => (a.1.1,(chart a).1,(chart a).2)) domain O := by
    intro a ha
    have hInv := (hHSub (H.map_target ha.1)).1
    have hOriginal := (hODE _ hInv.1 _ hInv.2).1.1
    change (a.1.1,(H.symm a).1.2-(H.symm a).2,ρ (H.symm a)) ∈ O
    rw [← (hHDer a ha.1).1]
    exact hOriginal
  have hCoeffC : ContinuousOn coeff domain :=
    seedJointAffineCoefficient_continuous hDomain ((hChart.of_le (by simp)).mono inter_subset_left)
      hψ.continuousOn hα.continuousOn hβ.continuousOn
      (fun a ha => (hψPos a ha).ne') (fun a ha => (hαPos a ha).ne')
      hProfile (fun _ ha => ha.2)
  obtain ⟨δ₂,hδ₂,hSmall⟩ := jointPolarRadiusGuard hDomain (hChart.mono inter_subset_left)
    hα.continuousOn hf (fun a ha => (hαPos a ha).ne') hProfile (fun _ ha => ha.2)
    hCoeffC hDomain₀ γ
  have hEq (p : X) (t : ℝ) (ht : ((p,t),(0 : ℝ)) ∈ H.source) : chart ((p,t),0) = (t,0) := by
    have hInit' := hInit (p,t) (hHSub ht).1.1
    have hw := H.left_inv ht
    rw [hH] at hw
    change H.symm ((p,t),ψ (p,t-0,ρ ((p,t),0))^2 * ρ ((p,t),0)) = ((p,t),0) at hw
    simp only [hInit',mul_zero] at hw
    simp only [chart,hw,sub_zero,hInit']
  have hAxisEq : (fun t : ℝ => chart ((p₀,t),0)) =ᶠ[𝓝 0] (fun t => (t,0)) := by
    have hLine : Continuous (fun t : ℝ => ((p₀,t),(0 : ℝ))) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    filter_upwards [hLine.continuousAt.preimage_mem_nhds
      (H.open_source.mem_nhds hH₀)] with t ht
    exact hEq p₀ t ht
  have hJointAxis : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), chart (z,0) = (z.2,0) := by
    have hLine : Continuous (fun z : X × ℝ => (z,(0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    filter_upwards [hLine.continuousAt.preimage_mem_nhds
      (H.open_source.mem_nhds hH₀)] with z hz
    exact hEq z.1 z.2 hz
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
  obtain ⟨δ₁,hδ₁,hTarget⟩ := Metric.mem_nhds_iff.mp
    (hGood.mem_nhds ⟨hDomain₀,half_lt_self hCoeff₀⟩)
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂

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
  let C : SeedPolarJointChart O P p₀ :=
    ⟨domain,chart,tipOf,hDomain,hDomain₀,hChart.mono inter_subset_left,
      hTip.mono (fun z hz => (hNear' (z,0) ⟨hz,neg_lt_zero.mpr hε,hε⟩).1.1.1),
      hTip₀,hProfile,hJointAxis,fun _ ha => ha.2⟩
  refine ⟨k₀,hk₀,ε,hε,S,isOpen_Ioo,convex_Ioo _ _,R,σ,
    hR.mono (fun y hy => (hNear' y hy).1),hσ.mono (fun y hy => (hNear' y hy).1),C,?_⟩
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
  have hTargetBall (r : ℝ) (hr : r ∈ K) : ((z.1,tip),r) ∈ ball ((p₀,0),0) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hTipNear',(abs_le.mpr hr).trans_lt (by linarith)⟩
  have hTargetFull (r : ℝ) (hr : r ∈ K) : ((z.1,tip),r) ∈ domain ∩ coeff ⁻¹' Ioi k₀ :=
    hTarget (mem_ball.mpr ((mem_ball.mp (hTargetBall r hr)).trans_le (min_le_left _ _)))
  have hBound (r : ℝ) (hr : r ∈ Icc 0 rim) :=
    hSmall _ (mem_ball.mpr ((mem_ball.mp (hTargetBall r (Ioo_subset_Icc_self (hArc hr)))).trans_le
      (min_le_right _ _)))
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
    fun u hu => ⟨hqAxis u hu,(hClock u (hUin hu)).2⟩,hq,hqInj,hqRim,?_,?_,hR₀,hRim₀,rfl,rfl,?_,?_⟩
  · intro a ha
    exact ⟨(hqLaw a ha).1.1,(hqLaw a ha).1.2,(hqLaw a ha).2⟩
  · have hClock₀ : HasDerivAt T (-(α (z.1,tip,0))⁻¹) 0 := by
      rw [← hT₀]
      exact (hClock 0 hU₀₀).2.2
    have hCoeffEq (r : ℝ) (hr : r ∈ Icc 0 rim) :
        seedUpper_k (fun a => ψ (z.1,a.1,a.2)) (fun a => α (z.1,a.1,a.2))
          (fun a => β (z.1,a.1,a.2)) q (0,r) = coeff ((z.1,tip),r) :=
      seedJointAffineCoefficient_eq hClock₀ hT₀
        ((hChart.contDiffAt (H.open_target.mem_nhds (hBound r hr).1.1)).differentiableAt (by simp))
    intro r hr
    have hChosen := hTargetFull r (Ioo_subset_Icc_self (hArc hr))
    have h₀ := hBound 0 ⟨le_rfl,hRim.le⟩
    have h := hBound r hr
    have hDiff : |coeff ((z.1,tip),r) - coeff ((z.1,tip),0)| ≤ 1/8 := by
      have hTri := abs_sub_le (coeff ((z.1,tip),r)) (coeff ((p₀,0),0)) (coeff ((z.1,tip),0))
      rw [abs_sub_comm (coeff ((p₀,0),0)) (coeff ((z.1,tip),0))] at hTri
      linarith only [h.2.1,h₀.2.1,hTri]
    have hScalar := jointScalarPullback_smooth (hChart.mono inter_subset_left) hf hProfile
    have hEq := jointPolarWeighted_eq hClock₀ hT₀
      ((hScalar.contDiffAt (hDomain.mem_nhds h.1)).differentiableAt (by simp))
    refine ⟨?_,?_,?_⟩
    · rw [hCoeffEq r hr]
      exact (show k₀ < coeff ((z.1,tip),r) from hChosen.2).le
    · rw [hCoeffEq r hr,hCoeffEq 0 ⟨le_rfl,hRim.le⟩]
      exact hDiff
    · rw [hEq.1,hEq.2]
      exact h.2.2
  · intro r hr
    exact (hTargetFull r (Ioo_subset_Icc_self hr)).1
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
