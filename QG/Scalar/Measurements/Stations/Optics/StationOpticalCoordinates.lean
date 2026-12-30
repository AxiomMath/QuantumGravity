import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlope

/-! Uniform domain for the signed optical and Bondi coordinates. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem opticalBox (θ : Param) (r : ℝ) :
    ball (θ,((0,0) : QuotientPoint)) r = ball θ r ×ˢ stationOpticalSquare r := by
  simp only [← ball_prod_same,Real.ball_eq_Ioo,zero_sub,zero_add,
    stationOpticalSquare,stationOpticalInterval]

/-- One smooth inverse chart and a common parameter-dependent clock give
the raw coordinates for every slice in the optical neighborhood. -/
theorem stationOpticalJointCoordinates {θ : Param} {τ : ℝ} (hτ : 0 < τ)
    {O : Set (Param × QuotientPoint)} (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O)
    {ψ α v : Param × QuotientPoint → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) (hα : ContDiffOn ℝ ∞ α O) (hv : ContDiffOn ℝ ∞ v O)
    (hP : 0 < ψ (θ,0,0)) (hA : 0 < α (θ,0,0)) (hV : 0 < v (θ,0,0)) :
    ∃ ε > (0:ℝ), ∃ F : Param × QuotientPoint → QuotientPoint,
      let U := ball θ ε ×ˢ stationOpticalSquare ε
      ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ (fun p => ψ (p.1,F p)) U ∧
      ContDiffOn ℝ ∞ (fun p => α (p.1,F p)) U ∧
      ∃ (J : Param × QuotientPoint → QuotientPoint) (K : Param × ℝ → ℝ)
        (V : Set (Param × QuotientPoint)),
        IsOpen V ∧ (θ,0,0) ∈ V ∧ ContDiffOn ℝ ∞ J V ∧ J (θ,0,0) = (0,0) ∧
        ContDiffAt ℝ ∞ K (θ,0) ∧ K (θ,0) = 0 ∧
        ∀ y ∈ ball θ ε, ∃ A : StationOpticalSlice τ ε
          (fun a => ψ (y,a)) (fun a => α (y,a)) (fun a => v (y,a)) (fun a => F (y,a)),
          A.K = (fun s => K (y,s)) ∧ ∀ b p, A.raw b p = J (y,p.1+K (y,b),p.2) := by
  obtain ⟨r,F,K,C,hF,hZ,hClock,hAlong⟩ := stationOpticalTime ho h₀ hv hV hα hA
  let o : Param × QuotientPoint := (θ,0,0)
  have hC₀ : C o = 0 := hZ.self_of_nhds
  have hO := ho.mem_nhds h₀
  have hSlope := stationOpticalSlope ho h₀ hψ hv.continuousOn hP hV
  have hDate : ∀ᶠ p in 𝓝 o, p.2.1 ∈ Ioo (-τ) τ :=
    continuousAt_snd.fst (Ioo_mem_nhds (neg_lt_zero.mpr hτ) hτ)
  have hPos : ∀ᶠ p in 𝓝 o, 0 < ψ p ∧ 0 < α p ∧ 0 < v p :=
    ((hψ.continuousOn.continuousAt hO).eventually_const_lt hP).and
      (((hα.continuousOn.continuousAt hO).eventually_const_lt hA).and
        ((hv.continuousOn.continuousAt hO).eventually_const_lt hV))
  obtain ⟨a,ha,hSmall⟩ := Metric.mem_nhds_iff.mp
    ((ho.eventually_mem h₀).and (hAlong.and (hDate.and (hPos.and hSlope))))
  let W := ball o a
  have hw : IsOpen W := isOpen_ball
  have hW : o ∈ W := mem_ball_self ha
  have hCW : ContDiffOn ℝ ∞ C W := fun _ h => (hSmall h).2.1.1.contDiffWithinAt
  have hd : deriv (fun s => C (θ,s,0)) 0 ≠ 0 :=
    (hAlong.self_of_nhds.2.1.deriv.trans_ne (neg_ne_zero.mpr hA.ne'))
  obtain ⟨H,hH,hSub,hMap,hInv⟩ := stationOpticalInverse hw hW hCW
    (hψ.mono (fun _ h => (hSmall h).1)) hP hC₀ hd
  have hOrigin : H o = o := by
    rw [hMap o hH]
    change (θ,C o,ψ o^2*0) = (θ,0,0)
    rw [hC₀,mul_zero]
  have hTarget : o ∈ H.target := hOrigin ▸ H.map_source hH
  obtain ⟨d,hd',hBox⟩ := Metric.mem_nhds_iff.mp (H.open_target.mem_nhds hTarget)
  rw [show o = (θ,0,0) from rfl,opticalBox] at hBox
  let D := ball θ r ×ˢ stationOpticalSquare r
  have hr := hF.positive
  have hθ : θ ∈ ball θ r := mem_ball_self hr
  have hi : (0:ℝ) ∈ stationOpticalInterval r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hD : o ∈ D := ⟨hθ,hi,hi⟩
  have hD' : IsOpen D := isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  let J := fun p : Param × QuotientPoint => (p.1,F p)
  have hJ : ContinuousAt J o :=
    continuousAt_fst.prodMk (hF.smooth.continuousOn.continuousAt (hD'.mem_nhds hD))
  have hJ₀ : J o = o := Prod.ext rfl (hF.equator _ hθ _ hi)
  have hJH : ContinuousAt (H ∘ J) o :=
    (H.continuousAt (show J o ∈ H.source by rw [hJ₀]; exact hH)).comp hJ
  have hJH₀ : (H ∘ J) o = o := by rw [Function.comp_apply,hJ₀,hOrigin]
  have hInner : ∀ᶠ p in 𝓝 o, (H (J p)).2 ∈ stationOpticalSquare (d/4) := by
    have hq : (0:ℝ) ∈ stationOpticalInterval (d/4) :=
      ⟨by linarith,by linarith⟩
    apply hJH.snd.tendsto ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds _)
    rw [hJH₀]
    exact ⟨hq,hq⟩
  have hY : ∀ᶠ p in 𝓝 o, p.1 ∈ ball θ d :=
    continuousAt_fst.tendsto (ball_mem_nhds θ hd')
  have hImg : ∀ᶠ p in 𝓝 o, J p ∈ H.source :=
    hJ.tendsto (H.open_source.mem_nhds (show J o ∈ H.source by rw [hJ₀]; exact hH))
  obtain ⟨ε,hε,hAll⟩ := Metric.mem_nhds_iff.mp ((hD'.eventually_mem hD).and
    ((H.open_source.eventually_mem hH).and (hY.and (hImg.and (hInner.and hClock)))))
  rw [show o = (θ,0,0) from rfl,opticalBox] at hAll
  let U := ball θ ε ×ˢ stationOpticalSquare ε
  have hUD : U ⊆ D := fun _ h => (hAll h).1
  have hUO : MapsTo J U O := fun _ h => hF.image _ (hUD h)
  have hF' := hF.smooth.mono hUD
  have hJ' : ContDiffOn ℝ ∞ J U := contDiffOn_fst.prodMk hF'
  have hInv₀ : H.symm o = o := by
    have h := H.left_inv hH
    rwa [hOrigin] at h
  have hF₀ : F o = (0,0) := congrArg Prod.snd hJ₀
  have hK₀ : K (θ,0) = 0 := by
    have h := hClock.self_of_nhds.1
    change C (θ,F o) = K (θ,0+0) at h
    rw [hF₀,zero_add] at h
    exact h.symm.trans hC₀
  have hK : ContDiffAt ℝ ∞ K (θ,0) := by
    have h := hClock.self_of_nhds.2.1
    change ContDiffAt ℝ ∞ K (θ,0+0) at h
    rw [zero_add] at h
    exact h
  refine ⟨ε,hε,F,hF',hψ.comp hJ' hUO,hα.comp hJ' hUO,
    fun p => (H.symm p).2,K,H.target,H.open_target,hTarget,hInv.snd,
    congrArg Prod.snd hInv₀,hK,hK₀,?_⟩
  intro y hy
  have hM (p : QuotientPoint) (hp : p ∈ stationOpticalSquare ε) : (y,p) ∈ U := ⟨hy,hp⟩
  have hI : (0:ℝ) ∈ stationOpticalInterval ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hDate' (p : QuotientPoint) (hp : (y,p) ∈ H.source) :
      p.1 ∈ Ioo (-τ) τ := (hSmall (hSub hp)).2.2.1
  have hScale (p : QuotientPoint) (hp : p ∈ stationOpticalSquare ε) :
      (K (y,p.1+p.2),ψ (y,F (y,p))^2*(F (y,p)).2) ∈ stationOpticalSquare (d/4) := by
    obtain ⟨_,_,_,hfo,hsm,he,_⟩ := hAll (hM p hp)
    rw [hMap _ hfo] at hsm
    change (C (y,F (y,p)),ψ (y,F (y,p))^2*(F (y,p)).2) ∈ stationOpticalSquare (d/4) at hsm
    rw [he] at hsm
    exact hsm
  have hKd (b : ℝ) (hb : b ∈ stationOpticalInterval ε) :
      K (y,b) ∈ stationOpticalInterval (d/4) := by
    simpa only [zero_add] using (hScale (0,b) ⟨hI,hb⟩).1
  refine ⟨{
    y := y
    H := H
    K := fun s => K (y,s)
    C := fun p => C (y,p)
    δ := d/2
    large := half_pos hd'
    width := hε
    inverse := hInv
    first := fun p h => by rw [hMap p h]
    chart := fun _ h => hMap _ h
    date := hDate'
    pos := fun _ h => (hSmall (hSub h)).2.2.2.1
    axis := fun _ h => (hSmall (hSub h)).2.1.2.1
    slope := ?_
    original := fun p hp => (hAll (hM p hp)).2.1
    target := ?_
    smooth := hF'.comp (contDiffOn_const.prodMk contDiffOn_id) hM
    equator := ?_
    reflect := fun p hp => hF.reflect _ (hUD (hM p hp))
    radius := fun p hp => hF.radius _ (hUD (hM p hp))
    jets := fun p hp => hF.jets y (hUD (hM p hp)).1 p (hUD (hM p hp)).2
    image := fun p hp => (hAll (hM p hp)).2.2.2.1
    clock := fun p hp => (hAll (hM p hp)).2.2.2.2.2.1
    speed := ?_
    inside := ?_ },rfl,fun _ _ => rfl⟩
  · intro p hp
    obtain ⟨hO',⟨hc,_,hz⟩,_,_,hs⟩ := hSmall (hSub hp)
    have hLine : ContDiff ℝ ∞ (fun q : QuotientPoint => (y,q)) :=
      contDiff_const.prodMk contDiff_id
    exact ⟨(hc.comp p hLine.contDiffAt).differentiableAt (by simp),
      ((hψ.contDiffAt (ho.mem_nhds hO')).comp p hLine.contDiffAt).differentiableAt (by simp),
      hz,hs⟩
  · intro b hb p hp
    obtain ⟨hl,hu⟩ := hKd b hb
    refine hBox ⟨(hAll (hM (0,b) ⟨hI,hb⟩)).2.2.1,?_,?_⟩
    · constructor <;> linarith only [hl,hu,hp.1.1,hp.1.2,hd']
    · constructor <;> linarith only [hp.2.1,hp.2.2,hd']
  · intro b hb
    have h := hUD (hM (0,b) ⟨hI,hb⟩)
    exact hF.equator y h.1 b h.2.2
  · intro p hp
    obtain ⟨hk,hn⟩ := (hAll (hM p hp)).2.2.2.2.2.2
    exact ⟨hk.comp _ (contDiffAt_const.prodMk contDiffAt_id),hn⟩
  · intro b hb p hp
    obtain ⟨hl,hu⟩ := hKd b hb
    obtain ⟨⟨hl',hu'⟩,⟨hlr,hur⟩⟩ := hScale p hp
    refine ⟨?_,?_⟩
    · constructor <;> linarith only [hl,hu,hl',hu']
    · constructor <;> linarith only [hlr,hur,hd']

/-- Both the original physical arc and the wider conformal coordinate
patch fit into the inverse clock chart on one parameter neighborhood. -/
theorem stationOpticalCoordinates {θ : Param} {τ : ℝ} (hτ : 0 < τ)
    {O : Set (Param × QuotientPoint)} (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O)
    {ψ α v : Param × QuotientPoint → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) (hα : ContDiffOn ℝ ∞ α O) (hv : ContDiffOn ℝ ∞ v O)
    (hP : 0 < ψ (θ,0,0)) (hA : 0 < α (θ,0,0)) (hV : 0 < v (θ,0,0)) :
    ∃ ε > (0:ℝ), ∃ F : Param × QuotientPoint → QuotientPoint,
      let U := ball θ ε ×ˢ stationOpticalSquare ε
      ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ (fun p => ψ (p.1,F p)) U ∧
      ContDiffOn ℝ ∞ (fun p => α (p.1,F p)) U ∧
      ∀ y ∈ ball θ ε, Nonempty (StationOpticalSlice τ ε
        (fun a => ψ (y,a)) (fun a => α (y,a)) (fun a => v (y,a)) (fun a => F (y,a))) := by
  obtain ⟨ε,hε,F,hF',hψF,hαF,J,K,V,hOpen,hMem,hJ,hJ₀,hK,hK₀,hSlice⟩ :=
    stationOpticalJointCoordinates hτ ho h₀ hψ hα hv hP hA hV
  refine ⟨ε,hε,F,hF',hψF,hαF,?_⟩
  intro y hy
  obtain ⟨A,_,_⟩ := hSlice y hy
  exact ⟨A⟩

end QG.Scalar.Measurements.Stations
