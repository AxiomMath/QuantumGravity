import QG.Scalar.Measurements.Area.Focusing.AreaFocusingFiniteLocalFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.LocallyConstant.Basic

/-! Joint finite-order flow on a finite interval for a compactly supported vector field. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [FiniteDimensional ℝ X] in
private theorem slabTrajectory_shift {f : X → X} {K : ℝ≥0} (hLip : LipschitzWith K f)
    {A P : ℝ → X} {l u s t r : ℝ} (hr : 0 < r)
    (hA : ∀ v ∈ Ioo l u, HasDerivAt A (f (A v)) v)
    (hP : ∀ v ∈ Ioo (-r) r, HasDerivAt P (f (P v)) v)
    (hInit : P 0 = A s) (hs : s ∈ Ioo l u) (ht : t ∈ Ioo l u)
    (hTs : t-s ∈ Ioo (-r) r) : P (t-s) = A t := by
  let a := max l (s-r)
  let b := min u (s+r)
  have hs' : s ∈ Ioo a b :=
    ⟨max_lt hs.1 (by linarith),lt_min hs.2 (by linarith)⟩
  have ht' : t ∈ Ioo a b :=
    ⟨max_lt ht.1 (by linarith [hTs.1]),lt_min ht.2 (by linarith [hTs.2])⟩
  have hSub (v : ℝ) (hv : v ∈ Ioo a b) : v ∈ Ioo l u :=
    ⟨(le_max_left _ _).trans_lt hv.1,hv.2.trans_le (min_le_left _ _)⟩
  have hSub' (v : ℝ) (hv : v ∈ Ioo a b) : v-s ∈ Ioo (-r) r := by
    have h₁ := (le_max_right l (s-r)).trans_lt hv.1
    have h₂ := hv.2.trans_le (min_le_right u (s+r))
    exact ⟨by linarith,by linarith⟩
  exact (ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ) (K := K)
    (fun _ _ => hLip.lipschitzOnWith) hs'
    (fun v hv => ⟨(hP (v-s) (hSub' v hv)).comp_sub_const v s,mem_univ _⟩)
    (fun v hv => ⟨hA v (hSub v hv),mem_univ _⟩)
    (by simpa only [sub_self] using hInit)) ht'

private theorem slabFlow_contDiffOn {m : ℕ} (hm : 1 ≤ m)
    {f : X → X} (hf : ContDiff ℝ m f) {K : ℝ≥0} (hLip : LipschitzWith K f)
    {D : Set X} (hD : IsOpen D) {l u : ℝ} (h0 : (0 : ℝ) ∈ Ioo l u)
    {A : X × ℝ → X} (hCont : ContinuousOn A (D ×ˢ Ioo l u))
    (hInit : ∀ x ∈ D, A (x,0) = x)
    (hODE : ∀ x ∈ D, ∀ t ∈ Ioo l u, HasDerivAt (fun s => A (x,s)) (f (A (x,t))) t) :
    ContDiffOn ℝ m A (D ×ˢ Ioo l u) := by
  intro q hq
  let x := q.1
  let J := Ioo l u
  have hx : x ∈ D := hq.1
  have ht : q.2 ∈ J := hq.2
  have hContAt {z : X} {t : ℝ} (hz : z ∈ D) (ht : t ∈ J) :
      ContinuousAt A (z,t) :=
    hCont.continuousAt ((hD.prod isOpen_Ioo).mem_nhds ⟨hz,ht⟩)
  have hSlice (s : ℝ) (hs : s ∈ J) : ContinuousAt (fun z => A (z,s)) x :=
    (hContAt hx hs).comp (f := fun z => (z,s)) (continuousAt_id.prodMk continuousAt_const)
  have hLine (s : ℝ) (hs : s ∈ J) : ContinuousAt (fun t => A (x,t)) s :=
    (hContAt hx hs).comp (f := fun t => (x,t)) (continuousAt_const.prodMk continuousAt_id)
  let regular (s : J) : Prop := ContDiffAt ℝ m (fun z => A (z,s.val)) x
  have hRegular : IsLocallyConstant regular := by
    apply (IsLocallyConstant.iff_eventually_eq regular).mpr
    intro s
    obtain ⟨r,hr,P,hP,hAtZero,hPD⟩ := exists_contDiff_local_flow hm isOpen_univ hf.contDiffOn
      (mem_univ (A (x,s.val)))
    let center := A (x,s.val)
    have hr0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
    have hNear (t v : J) (hTv : t.val-v.val ∈ Ioo (-r) r)
        (hBall : A (x,v.val) ∈ ball center r) :
        (fun z => A (z,t.val)) =ᶠ[𝓝 x] fun z => P (A (z,v.val),t.val-v.val) := by
      filter_upwards [hD.mem_nhds hx,(hSlice v.val v.property).preimage_mem_nhds
        (isOpen_ball.mem_nhds hBall)] with z hz hZ
      exact (slabTrajectory_shift hLip hr (hODE z hz) (fun _ hw => (hPD _ hZ _ hw).2)
        (hAtZero _ hZ) v.property t.property hTv).symm
    have hStep (t v : J) (hTv : t.val-v.val ∈ Ioo (-r) r)
        (hBall : A (x,v.val) ∈ ball center r) : regular v → regular t := by
      intro hv
      have hPA := hP.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
        (show (A (x,v.val),t.val-v.val) ∈ ball center r ×ˢ Ioo (-r) r from ⟨hBall,hTv⟩))
      exact (hPA.comp x (hv.prodMk contDiffAt_const)).congr_of_eventuallyEq (hNear t v hTv hBall)
    have hClose : ∀ᶠ t : J in 𝓝 s, t.val-s.val ∈ Ioo (-r) r :=
      (continuousAt_subtype_val.sub continuousAt_const).preimage_mem_nhds
        (by change Ioo (-r) r ∈ 𝓝 (s.val-s.val); rw [sub_self]; exact isOpen_Ioo.mem_nhds hr0)
    have hCloseState : ∀ᶠ t : J in 𝓝 s, A (x,t.val) ∈ ball center r :=
      ((hLine s.val s.property).comp continuousAt_subtype_val).preimage_mem_nhds
        (ball_mem_nhds _ hr)
    filter_upwards [hClose,hCloseState] with t hTs htState
    have hSt : s.val-t.val ∈ Ioo (-r) r := ⟨by linarith [hTs.2],by linarith [hTs.1]⟩
    exact propext ⟨hStep s t hSt htState,hStep t s hTs (mem_ball_self hr)⟩
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp
    (convex_Ioo l u).isPreconnected
  have hBase : regular ⟨0,h0⟩ := by
    have hNear : ∀ᶠ z in 𝓝 x, z ∈ D := hD.mem_nhds hx
    exact contDiffAt_id.congr_of_eventuallyEq (hNear.mono fun z hz => hInit z hz)
  have hTime : regular ⟨q.2,ht⟩ := by
    rw [hRegular.apply_eq_of_preconnectedSpace ⟨q.2,ht⟩ ⟨0,h0⟩]
    exact hBase
  obtain ⟨r,hr,P,hP,hAtZero,hPD⟩ := exists_contDiff_local_flow hm isOpen_univ hf.contDiffOn
    (mem_univ (A (x,q.2)))
  have hr0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
  have hPair : ContDiffAt ℝ m (fun p : X × ℝ => (A (p.1,q.2),p.2-q.2)) q :=
    (hTime.comp q contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hPA := hP.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
    (show (A (x,q.2),(0 : ℝ)) ∈ ball (A (x,q.2)) r ×ˢ Ioo (-r) r from
      ⟨mem_ball_self hr,hr0⟩))
  have hPA' : ContDiffAt ℝ m P (A (q.1,q.2),q.2-q.2) := by
    rw [sub_self]
    exact hPA
  have hSmooth : ContDiffAt ℝ m (fun p : X × ℝ => P (A (p.1,q.2),p.2-q.2)) q :=
    hPA'.comp q hPair
  apply (hSmooth.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hNearState : ∀ᶠ p : X × ℝ in 𝓝 q, A (p.1,q.2) ∈ ball (A (x,q.2)) r :=
    ((hSlice q.2 ht).comp (f := Prod.fst) (x := q) continuousAt_fst).preimage_mem_nhds (ball_mem_nhds _ hr)
  have hNearTime : ∀ᶠ p : X × ℝ in 𝓝 q, p.2-q.2 ∈ Ioo (-r) r :=
    (continuousAt_snd.sub continuousAt_const).preimage_mem_nhds
      (by change Ioo (-r) r ∈ 𝓝 (q.2-q.2); rw [sub_self]; exact isOpen_Ioo.mem_nhds hr0)
  filter_upwards [(hD.prod isOpen_Ioo).mem_nhds hq,hNearState,hNearTime] with p hp hpState hpTime
  exact (slabTrajectory_shift hLip hr (hODE p.1 hp.1) (fun _ hv => (hPD _ hpState _ hv).2)
    (hAtZero _ hpState) ht hp.2 hpTime).symm

set_option maxHeartbeats 650000 in
/-- One jointly smooth family on a prescribed finite signed interval for a globally
bounded Lipschitz vector field. -/
theorem bounded_contDiff_slab_flow {m : ℕ} (hm : 1 ≤ m) {f : X → X}
    (hf : ContDiff ℝ m f) {L K : ℝ≥0} (hL : ∀ x, ‖f x‖ ≤ L) (hK : LipschitzWith K f)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ A : X × ℝ → X, ContDiffOn ℝ m A (ball 0 R ×ˢ Ioo (-T) T) ∧
      ∀ x ∈ ball 0 R, A (x,0) = x ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => A (x,s)) (f (A (x,t))) t := by
  let t₀ : Icc (-T) T := ⟨0,by constructor <;> linarith⟩
  let r : ℝ≥0 := ⟨R,hR.le⟩
  let a : ℝ≥0 := r + L * ⟨T,hT.le⟩
  have hPicard : IsPicardLindelof (fun (_ : ℝ) => f) t₀ (0 : X) a r L K := by
    refine IsPicardLindelof.of_time_independent (fun x _ => hL x) hK.lipschitzOnWith ?_
    change (L : ℝ) * max (T-0) (0 - -T) ≤ (a : ℝ) - r
    simp only [sub_zero,zero_sub,neg_neg,max_self,a,NNReal.coe_add,add_sub_cancel_left]
    exact le_rfl
  obtain ⟨A,hA,hCont⟩ := hPicard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hODE (x : X) (hx : x ∈ ball 0 R) (t : ℝ) (ht : t ∈ Ioo (-T) T) :
      HasDerivAt (fun s => A (x,s)) (f (A (x,t))) t :=
    ((hA x (ball_subset_closedBall hx)).2 t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hInit (x : X) (hx : x ∈ ball 0 R) : A (x,0) = x :=
    (hA x (ball_subset_closedBall hx)).1
  exact ⟨A,slabFlow_contDiffOn hm hf hK isOpen_ball ⟨neg_lt_zero.mpr hT,hT⟩
    (hCont.mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)) hInit hODE,
    fun x hx => ⟨hInit x hx,hODE x hx⟩⟩

end QG.Scalar.Laboratory
