import QG.Scalar.Measurements.Stations.Optics.StationOpticalFamily
import QG.Scalar.Measurements.Stations.Optics.StationOpticalFoot
import QG.Scalar.Measurements.Stations.Optics.StationOpticalProper

/-! The proper clock as a function of the incoming equatorial label. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000


/-- A single clock serves all incoming rays. Its axis normalization
uses the registered lapse, including at the central point. -/
theorem stationOpticalTime {θ : Param} {O : Set (Param × QuotientPoint)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {v α : Param × QuotientPoint → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hp : 0 < v (θ,0,0))
    (hα : ContDiffOn ℝ ∞ α O) (ha : 0 < α (θ,0,0)) :
    ∃ (ε : ℝ) (F : Param × QuotientPoint → QuotientPoint)
      (K : Param × ℝ → ℝ) (C : Param × QuotientPoint → ℝ),
      StationOpticalChart θ O v ε F ∧
      (∀ᶠ y in 𝓝 θ, C (y,0,0) = 0) ∧
      (∀ᶠ p : Param × QuotientPoint in 𝓝 (θ,0,0),
        C (p.1,F p) = K (p.1,p.2.1+p.2.2) ∧
        ContDiffAt ℝ ∞ K (p.1,p.2.1+p.2.2) ∧
        deriv (fun s => K (p.1,s)) (p.2.1+p.2.2) < 0) ∧
      ∀ᶠ p : Param × QuotientPoint in 𝓝 (θ,0,0), ContDiffAt ℝ ∞ C p ∧
        HasDerivAt (fun s => C (p.1,s,0)) (-α (p.1,p.2.1,0)) p.2.1 ∧
        fderiv ℝ (fun a => C (p.1,a)) p.2 (1,-v p) = 0 := by
  obtain ⟨ε,F,hF,U,R,hu,hU,hR,hFlow,hRad⟩ := stationOpticalFamily ho h₀ hv hp
  obtain ⟨V,W,B,hv',hw,hV,hW,_,hB,hFoot,hRay⟩ :=
    stationOpticalFoot hu hU hR (fun p h => (hFlow p h).1) (fun p h => (hFlow p h).2)
  let I := Ioo (-ε) ε
  let D := ball θ ε ×ˢ I ×ˢ I
  have hd : IsOpen D := isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hi : (0:ℝ) ∈ I := ⟨neg_lt_zero.mpr hF.positive,hF.positive⟩
  have hθ := mem_ball_self (x := θ) hF.positive
  have hD : (θ,0,0) ∈ D := ⟨hθ,hi,hi⟩
  have hD₀ := hd.mem_nhds hD
  have hF₀ := hF.equator θ hθ 0 hi
  let J := fun p : Param × QuotientPoint => (p.1,p.2.1+p.2.2,(F p).1)
  have hJ : ContinuousAt J (θ,0,0) := continuousAt_fst.prodMk
    ((continuousAt_snd.fst.add continuousAt_snd.snd).prodMk
      (hF.smooth.contDiffAt hD₀).fst.continuousAt)
  have hJ₀ : J (θ,0,0) = (θ,0,0) := by simp [J,hF₀]
  have hBF : ∀ᶠ p : Param × QuotientPoint in 𝓝 (θ,0,0), B (p.1,F p) = p.2.1+p.2.2 := by
    filter_upwards [hD₀,hJ.preimage_mem_nhds (hv'.mem_nhds (hJ₀.symm ▸ hV))] with p hd' hj
    have he := (hFoot (J p) hj).2
    change B (p.1,(F p).1,R (p.1,p.2.1+p.2.2,(F p).1)) = _ at he
    rwa [hRad p hd'] at he
  let line := fun p : Param × ℝ => (p.1,p.2,(0:ℝ))
  let T := fun p => (F (line p)).1
  have hl : ContDiff ℝ ∞ line := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have ht : Tendsto line (𝓝 (θ,0)) (𝓝 (θ,0,0)) := hl.continuous.continuousAt
  have hZ : ∀ᶠ y in 𝓝 θ, T (y,0) = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hθ] with y hy
    exact congrArg Prod.fst (hF.equator y hy 0 hi)
  have hTZ : ∀ᶠ p : Param × ℝ in 𝓝 (θ,0), B (p.1,T p,0) = p.2 := by
    filter_upwards [ht.eventually hBF,ht.eventually (hd.eventually_mem hD)] with p he hm
    have hRefl := congrArg Prod.snd (hF.reflect (line p) hm)
    change (F (p.1,p.2,-(0:ℝ))).2 = -(F (line p)).2 at hRefl
    rw [neg_zero] at hRefl
    have hZero : (F (line p)).2 = 0 := by
      change (F (line p)).2 = -(F (line p)).2 at hRefl
      linarith
    have hPoint : (T p,(0:ℝ)) = F (line p) := Prod.ext rfl hZero.symm
    rw [hPoint]
    simpa only [line,add_zero] using he
  have hT : 0 < deriv (fun s => T (θ,s)) 0 := by
    let f := fun p => F (θ,p)
    let L := fderiv ℝ f (0,0)
    obtain ⟨hA,hB',_⟩ := hF.jets θ hθ (0,0) ⟨hi,hi⟩
    have hf : DifferentiableAt ℝ f (0,0) :=
      ((hF.smooth.contDiffAt hD₀).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)
    have hL : HasDerivAt (fun s => T (θ,s)) (L (1,0)).1 0 := by
      have he := hf.hasFDerivAt.fst.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 (0:ℝ))) rfl
      exact he
    have hEq : L (1,1) + L (1,-1) = (2:ℝ) • L (1,0) := by
      rw [← map_add,← map_smul]
      congr 1
      apply Prod.ext <;> norm_num [Prod.mk_add_mk,Prod.smul_mk]
    have ht' := congrArg Prod.fst hEq
    change (L (1,1)).1 + (L (1,-1)).1 = 2*(L (1,0)).1 at ht'
    change 0 < (L (1,1)).1 at hA
    change 0 < (L (1,-1)).1 at hB'
    rw [hL.deriv]
    linarith
  obtain ⟨K,hK₀,hK⟩ := stationOpticalProper (T := T) (A := α ∘ line)
    (B := B ∘ line) ha hT hZ hTZ
    ((ht.eventually (hd.eventually_mem hD)).mono fun p h =>
      (hF.smooth.contDiffAt (hd.mem_nhds h)).fst.comp p hl.contDiffAt)
    ((ht.eventually (ho.eventually_mem h₀)).mono fun p h =>
      (hα.contDiffAt (ho.mem_nhds h)).comp p hl.contDiffAt)
  let Y := fun p : Param × QuotientPoint => (p.1,B p)
  let C := K ∘ Y
  have hB₀ : B (θ,0,0) = 0 := by
    simpa only [hF₀,add_zero] using hBF.self_of_nhds
  have hY : Tendsto Y (𝓝 (θ,0,0)) (𝓝 (θ,0)) := by
    have h := (continuousAt_fst (p := (θ,((0,0) : QuotientPoint)))).prodMk
      (hB.contDiffAt (hw.mem_nhds hW)).continuousAt
    simpa only [Y,hB₀] using h.tendsto
  have hSum : Tendsto (fun p : Param × QuotientPoint => (p.1,p.2.1+p.2.2))
      (𝓝 (θ,0,0)) (𝓝 (θ,0)) := by
    have h : Continuous (fun p : Param × QuotientPoint => (p.1,p.2.1+p.2.2)) := by fun_prop
    simpa only [add_zero] using h.continuousAt (x := (θ,0,0)) |>.tendsto
  refine ⟨ε,F,K,C,hF,?_,?_,?_⟩
  · have hLine : Tendsto (fun y : Param => (y,((0,0) : QuotientPoint))) (𝓝 θ) (𝓝 (θ,0,0)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hK₀,hLine.eventually hBF,isOpen_ball.mem_nhds hθ] with y hy he hb
    have h₁ : B (y,0,0) = 0 := by
      simpa only [hF.equator y hb 0 hi,add_zero] using he
    simpa only [C,Function.comp_apply,Y,h₁] using hy
  · filter_upwards [hBF,hSum.eventually hK] with p hb hk
    refine ⟨?_,hk.1,hk.2.1⟩
    change K (p.1,B (p.1,F p)) = _
    rw [hb]
  · filter_upwards [hw.eventually_mem hW,hY.eventually hK,
      (continuous_fst.prodMk continuous_snd.fst).continuousAt.tendsto.eventually hK]
      with p hw' hk hk'
    have hb := hB.contDiffAt (hw.mem_nhds hw')
    refine ⟨hk.1.comp p (contDiffAt_fst.prodMk hb),hk'.2.2,?_⟩
    have hb' : DifferentiableAt ℝ (fun a => B (p.1,a)) p.2 :=
      (hb.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hk₁ : DifferentiableAt ℝ (fun s => K (p.1,s)) (B p) :=
      (hk.1.comp (B p) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hz := (hk₁.hasFDerivAt.comp p.2 hb'.hasFDerivAt).fderiv
    change fderiv ℝ ((fun s => K (p.1,s)) ∘ fun a => B (p.1,a)) p.2 (1,-v p) = 0
    rw [hz,ContinuousLinearMap.comp_apply,(hRay p hw').2.2,map_zero]

end QG.Scalar.Measurements.Stations
