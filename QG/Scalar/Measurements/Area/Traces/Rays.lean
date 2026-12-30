import QG.Scalar.Measurements.Area.Traces.Spray

/-! One family for every complete compact segment, with full smoothness on the
chosen amplitude interval. On an open collar of the unit sphere these are
the original affine rays. Off that collar continue the vacuum part linearly. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Fields
open private parallelConnection parallelConnection_apply
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedScreenTransport

def collar := ball (0 : Space3) (3/2)

theorem sphere_collar : sphere (0 : Space3) 1 ⊆ collar := by
  intro n hn
  exact mem_ball.mpr ((mem_sphere.mp hn).trans_lt (by norm_num))

private def cutoff : ContDiffBump (0 : Space3) := ⟨3/2,2,by norm_num,by norm_num⟩

private def clip (n : Space3) : Space3 := cutoff n • n

private theorem clip_in (n : Space3) : clip n ∈ closedBall (0 : Space3) 2 := by
  rw [mem_closedBall, dist_zero_right, clip, norm_smul, Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
  by_cases h : ‖n‖ ≤ 2
  · exact (mul_le_of_le_one_left (norm_nonneg n) cutoff.le_one).trans h
  rw [cutoff.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_ge h),zero_mul]
  norm_num

private theorem clip_eq {n : Space3} (hn : n ∈ collar) : clip n = n := by
  rw [clip,cutoff.one_of_mem_closedBall (ball_subset_closedBall hn),one_smul]

def rays (g : ℝ → Metric4) (tip : Four) (E : Frame) (a : ℝ) : Rays :=
  fun n t => (flight g tip E a (clip n) t).1.1.2 + t • ((0,n-clip n) : Four)

def speed (g : ℝ → Metric4) (tip : Four) (E : Frame) (a : ℝ) : Rays :=
  fun n t => (flight g tip E a (clip n) t).1.2

def screen (g : ℝ → Metric4) (tip : Four) (E : Frame) (a : ℝ) (n : Space3) (t : ℝ) :
    ScreenMap := (flight g tip E a (clip n) t).2

variable {g : ℝ → Metric4} {V : Set (ℝ × Four)} {tip : Four} {E : Frame} {r : ℝ}

theorem rays_vacuum (h : MetricDomain g V) (e : Vertex g tip E r)
    (n : Space3) (t : ℝ) : rays g tip E 0 n t = tip + t • ((-1,n) : Four) := by
  simp only [rays, flight_vacuum h e, add_assoc, ← smul_add]
  simp

theorem speed_vacuum (h : MetricDomain g V) (e : Vertex g tip E r)
    (n : Space3) (hn : n ∈ collar) (t : ℝ) : speed g tip E 0 n t = (-1,n) := by
  rw [speed,clip_eq hn,flight_vacuum h e]

abbrev Screen := ℝ → Space3 → ℝ → ScreenMap

/-- The launch and transport identities hold throughout the open collar.
The regularity clauses extend to every angular argument. -/
structure Slab (g : ℝ → Metric4) (V : Set (ℝ × Four)) (tip : Four) (E : Frame)
    (U W : ℝ → Rays) (S : Screen) (A T : Set ℝ) : Prop where
  ray : ContDiffOn ℝ ∞ (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) ((A ×ˢ univ) ×ˢ T)
  velocity : ContDiffOn ℝ ∞ (fun p : (ℝ × Space3) × ℝ => W p.1.1 p.1.2 p.2) ((A ×ˢ univ) ×ˢ T)
  frame : ContDiffOn ℝ ∞ (fun p : (ℝ × Space3) × ℝ => S p.1.1 p.1.2 p.2) ((A ×ˢ univ) ×ˢ T)
  launch : ∀ a ∈ A, ∀ n ∈ collar, U a n 0 = tip ∧ W a n 0 = E a (-1,n)
  screen : ∀ a ∈ A, ∀ n ∈ collar, ∀ v : Space3, S a n 0 v = E a (0,v)
  evolve : ∀ a ∈ A, ∀ n ∈ collar, ∀ t ∈ T, (a,U a n t) ∈ V ∧
    HasDerivAt (U a n) (W a n t) t ∧
    HasDerivAt (W a n) (-connectionAlong (g a) (U a n t) (W a n t) (W a n t)) t
  parallel : ∀ a ∈ A, ∀ n ∈ collar, ∀ t ∈ T, ∀ v : Space3,
    HasDerivAt (fun s => S a n s v)
      (-connectionAlong (g a) (U a n t) (W a n t) (S a n t v)) t

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
theorem slab_exists (h : MetricDomain g V) (e : Vertex g tip E r)
    {B : ℝ} (hB : 0 < B) :
    ∃ ε > (0 : ℝ), ∃ d > (0 : ℝ), Ioo (-ε) ε ⊆ Ioo (-r) r ∧
      Slab g V tip E (rays g tip E) (speed g tip E) (screen g tip E)
        (Ioo (-ε) ε) (Ioo (-d) (B+d)) := by
  obtain ⟨ε,hε,d,hd,ha,hr⟩ := flight_box h e hB
  let A := Ioo (-ε) ε
  let T := Ioo (-d) (B+d)
  let P := (A ×ˢ (univ : Set Space3)) ×ˢ T
  let Z (a : ℝ) (n : Space3) (t : ℝ) := flight g tip E a (clip n) t
  have hT : 0 ∈ T := ⟨neg_lt_zero.mpr hd,add_pos hB hd⟩
  have hD : IsOpen (stateDomain V) := (h.domain.prod isOpen_univ).prod isOpen_univ
  have hs : ContDiffOn ℝ 1 (spray g) (stateDomain V) := h.spray_smooth.of_le (by simp)
  have hclip : ContDiff ℝ ∞ clip := cutoff.contDiff.smul contDiff_id
  have hZ : ContDiffOn ℝ ∞ (fun p : (ℝ × Space3) × ℝ => Z p.1.1 p.1.2 p.2) P := by
    have hc : ContDiffOn ℝ ∞
        (fun p : (ℝ × Space3) × ℝ => launch tip E p.1.1 (clip p.1.2)) P :=
      e.launch_smooth.comp
        (contDiff_fst.fst.prodMk (hclip.comp contDiff_fst.snd)).contDiffOn
        (fun _ hp => ⟨ha hp.1.1, mem_univ _⟩)
    exact (endpoint_smooth hD h.spray_smooth).comp (hc.prodMk contDiff_snd.contDiffOn)
      (fun p hp => hr _ hp.1.1 _ (clip_in p.1.2) _ hp.2)
  have hInit (a : ℝ) (ha' : a ∈ A) (n : Space3) :
      Z a n 0 = launch tip E a (clip n) :=
    endpoint_zero hD hs (hr a ha' _ (clip_in n) 0 hT)
  have hODE (a : ℝ) (ha' : a ∈ A) (n : Space3) (t : ℝ) (ht : t ∈ T) :
      Z a n t ∈ stateDomain V ∧ HasDerivAt (Z a n) (spray g (Z a n t)) t :=
    endpoint_solves hD hs (hr a ha' _ (clip_in n) t ht)
  have hAmp (a : ℝ) (ha' : a ∈ A) (n : Space3) (t : ℝ) (ht : t ∈ T) :
      (Z a n t).1.1.1 = a := by
    have hConst (s : ℝ) (hs' : s ∈ T) : HasDerivAt (fun u => (Z a n u).1.1.1) 0 s :=
      (hODE a ha' n s hs').2.fst.fst.fst
    have he := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun s hs' => (hConst s hs').differentiableAt.differentiableWithinAt)
      (fun s hs' => (hConst s hs').deriv) ht hT
    exact he.trans (congrArg (fun z : RayState => z.1.1.1) (hInit a ha' n))
  have hU (a : ℝ) (n : Space3) (hn : n ∈ collar) :
      rays g tip E a n = fun t => (Z a n t).1.1.2 := by
    funext t
    simp [rays,Z,clip_eq hn]
  refine ⟨ε,hε,d,hd,ha,?_,hZ.fst.snd,hZ.snd,?_,?_,?_,?_⟩
  · exact hZ.fst.fst.snd.add (contDiff_snd.smul (contDiff_const.prodMk
      (contDiff_fst.snd.sub (hclip.comp contDiff_fst.snd)))).contDiffOn
  · intro a ha' n hn
    rw [hU a n hn]
    change (Z a n 0).1.1.2 = tip ∧ (Z a n 0).1.2 = _
    rw [hInit a ha' n,clip_eq hn]
    exact ⟨rfl,rfl⟩
  · intro a ha' n _ v
    change (Z a n 0).2 v = _
    rw [hInit a ha' n]
    rfl
  · intro a ha' n hn t ht
    obtain ⟨hV,hDer⟩ := hODE a ha' n t ht
    rw [hU a n hn]
    have hp : ((Z a n t).1.1.1,(Z a n t).1.1.2) ∈ V := hV.1.1
    rw [hAmp a ha' n t ht] at hp
    refine ⟨hp,hDer.fst.fst.snd,?_⟩
    have hv := hDer.fst.snd
    simp only [spray,signedGeodesicSpray,geodesicSpray,hAmp a ha' n t ht] at hv
    exact hv
  · intro a ha' n hn t ht v
    rw [hU a n hn]
    have hS : HasDerivAt (fun u => (Z a n u).2) (spray g (Z a n t)).2 t :=
      (hODE a ha' n t ht).2.snd
    have hv := hS.clm_apply (hasDerivAt_const t v)
    simp only [spray,hAmp a ha' n t ht,_root_.neg_apply,
      ContinuousLinearMap.comp_apply,parallelConnection_apply,map_zero,add_zero] at hv
    exact hv

end QG.Scalar.Measurements.Area.Sky
