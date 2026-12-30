import QG.Scalar.Geometry.Optical.Sampling

/-! Identify the analytic solution at every sufficiently small parameter
with each physical solution on its own square. Continuation uses only the
regularity in the two null coordinates at that parameter. -/

noncomputable section
open Set Filter Metric
open scoped Topology unitInterval

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- Analytic characteristic continuation of the two equatorial traces,
uniformly in both parameters, with uniqueness among smooth solutions. -/
theorem Initial.evolve (d : Initial) (γ : ℝ) :
    ∃ g : Argument → State, g 0 = d.base ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ q in 𝓝 (0 : Argument), ∀ {ε : ℝ} {f : Fields},
        q.2 ∈ square ε → f.Solution γ ε → d.agrees q.1 f ε → Samples (g q) f q.2 := by
  obtain ⟨B,j,g,hg₀,hg,h⟩ := d.iteration γ
  obtain ⟨δ,hδ,hBox⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨g,hg₀,hg,?_⟩
  filter_upwards [ball_mem_nhds (0 : Argument) hδ] with q hq ε f hp hf ha
  obtain ⟨w,hw,hSample⟩ := hf.profiles
  let p (t : unitInterval) := (t:ℝ) • q.2
  have hSmall (t : unitInterval) : ‖p t‖ ≤ ‖q.2‖ := by
    rw [show p t = (t:ℝ) • q.2 from rfl,norm_smul,Real.norm_of_nonneg t.property.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.property.2
  have hIn (t : unitInterval) := square_iff.mpr ((hSmall t).trans_lt (square_iff.mp hp))
  let a (t : unitInterval) : Argument := (q.1,p t)
  let v (t : unitInterval) := w ⟨p t,hIn t⟩
  have hp' : Continuous p := continuous_subtype_val.smul continuous_const
  have hc : Continuous a := continuous_const.prodMk hp'
  have hv : Continuous v := hw.comp (hp'.subtype_mk _)
  have hNear (t : unitInterval) : dist (a t) 0 < δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hq
    rw [dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨hq.1,(hSmall t).trans_lt hq.2⟩
  have hBranch (t : unitInterval) := (hBox (hNear t)).1
  have hFixed (t : unitInterval) : v t = iterate γ B j (a t,v t) := by
    obtain ⟨_,hB,hj⟩ := hBox (hNear t)
    exact (hSample ⟨p t,hIn t⟩).fixed hf (hIn t) ha hB hj
  have hInit : g (a 0) = v 0 := by
    have h0 (s : State) : iterate γ B j (a 0,s) = (B (q.1,0),j (q.1,0),0) := by
      simp [a,p,iterate_axis]
    exact ((hBranch 0).fixed.trans (h0 _)).trans ((hFixed 0).trans (h0 _)).symm
  have he := Branch.continue hBranch hc hv hFixed ⟨0,hInit⟩ 1
  have hq' : a 1 = q := by simp [a,p]
  have hs : Samples (v 1) f (a 1).2 := hSample ⟨p 1,hIn 1⟩
  rwa [← he,hq'] at hs

/-- Normalized signed radius, the metric and the Hawking mass.
The radius is `space p` times the normalized radius. -/
structure Germs where
  P : Argument → ℝ
  E : Argument → ℝ
  M : Argument → ℝ
  slope : AnalyticAt ℝ P 0
  factor : AnalyticAt ℝ E 0
  mass : AnalyticAt ℝ M 0
  axis : P 0 = 1
  flat : E 0 = 1

def Germs.reads (G : Germs) (q : Argument) (f : Fields) : Prop :=
  space q.2 * G.P q = f.r q.2 ∧ G.E q = f.E q.2 ∧
    G.M q = f.r q.2 * (1 - f.A q.2 * f.B q.2 / f.E q.2) / 2

private theorem read_profile {g : Argument → Profile} (hg : AnalyticAt ℝ g 0) (x : Segment) :
    AnalyticAt ℝ (fun q => g q x) 0 :=
  (ContinuousLinearMap.analyticAt (E := Profile) (F := ℝ)
    (ContinuousMap.evalCLM ℝ (M := ℝ) x) _).fun_comp hg

theorem Initial.germs (d : Initial) (γ : ℝ) :
    ∃ G : Germs, ∀ᶠ q in 𝓝 (0 : Argument), ∀ {ε : ℝ} {f : Fields},
      q.2 ∈ square ε → f.Solution γ ε → d.agrees q.1 f ε → G.reads q f := by
  obtain ⟨g,hg₀,hg,h⟩ := d.evolve γ
  let P (q : Argument) := alongAxis 0 (g q).1 origin
  let B (q : Argument) := (g q).1 origin
  let A (q : Argument) := (g q).1 origin.swap
  let L (q : Argument) := (g q).2.2 origin
  let r (q : Argument) := space q.2 * P q
  let E (q : Argument) := B q * (A q + 2 * r q * L q)
  let M (q : Argument) := r q * (1 - A q * B q / E q) / 2
  have hb := analyticAt_fst.fun_comp hg
  have hP : AnalyticAt ℝ P 0 := read_profile
    ((ContinuousLinearMap.analyticAt (E := Profile) (F := Profile) (alongAxis 0) _).fun_comp hb)
    origin
  have hB : AnalyticAt ℝ B 0 := read_profile hb origin
  have hA : AnalyticAt ℝ A 0 := read_profile hb origin.swap
  have hL : AnalyticAt ℝ L 0 :=
    read_profile (analyticAt_snd.fun_comp (analyticAt_snd.fun_comp hg)) origin
  have hx : AnalyticAt ℝ (fun q : Argument => space q.2) 0 :=
    ((analyticAt_fst.comp analyticAt_snd).fun_sub
      (analyticAt_snd.comp analyticAt_snd)).div analyticAt_const (by norm_num)
  have hr : AnalyticAt ℝ r 0 := hx.fun_mul hP
  have hE : AnalyticAt ℝ E 0 :=
    hB.fun_mul (hA.fun_add ((analyticAt_const.fun_mul hr).fun_mul hL))
  have hP₀ : P 0 = 1 := by simp [P,hg₀,base,alongAxis_one]
  have hE₀ : E 0 = 1 := by simp [E,A,B,L,hg₀,base]
  have hM : AnalyticAt ℝ M 0 :=
    (hr.fun_mul (analyticAt_const.fun_sub
      ((hA.fun_mul hB).div hE (by rw [hE₀]; norm_num)))).div analyticAt_const (by norm_num)
  refine ⟨⟨P,E,M,hP,hE,hM,hP₀,hE₀⟩,?_⟩
  filter_upwards [h] with q hw ε f hp hf ha
  have hs := hw hp hf ha
  have hRadius : r q = f.r q.2 := by
    unfold r P
    rw [hs.mean,point_origin,← hf.area_mean hp]
  have hB' : B q = f.B q.2 := hs.B origin
  have hA' : A q = f.A q.2 := (hs.B origin.swap).trans (hf.swap hp).symm
  have hL' : L q = f.L q.2 := hs.rate origin
  have hE' : E q = f.E q.2 := by
    unfold E
    rw [hB',hA',hRadius,hL',hf.swap hp,← hf.factor hp]
  refine ⟨hRadius,hE',?_⟩
  change M q = _
  unfold M
  rw [hRadius,hA',hB',hE']

end QG.Scalar.Geometry.Optical
