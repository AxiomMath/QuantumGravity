import QG.Scalar.Geometry.Spacetime.CausalSeedNeighborhood
import Mathlib.Topology.Sequences

/-! Compact trapping of exterior causal segments near a point whose closed
causal past or future toward the marked slice has no other exterior point. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- Ordered pairs `(q,p)` in which `q` lies on a causal segment from `p`
toward the original marked slice. -/
def towardsMarkedSliceGraph (A : Wait) : Set (Four × Four) :=
  {z | z.1.1 ∈ A.times ∧
    ((A.time ≤ z.1.1 ∧ Reaches A.metric A.times z.1 z.2) ∨
      (z.1.1 ≤ A.time ∧ Reaches A.metric A.times z.2 z.1))}

private theorem exterior_trap_of_local_compactness {X : Type*} [PseudoMetricSpace X]
    {D : Set (X × X)} {U N K W : Set X} {p : X} (hU : IsOpen U) (hW : IsOpen W)
    (hpN : p ∈ N) (hN : IsOpen N) (hpW : p ∈ W) (hK : IsCompact K)
    (hBound : ∀ {q z}, z ∈ N → (q,z) ∈ D → q ∈ K)
    (hExclusion : ∀ q ∉ U, (q,p) ∈ closure D → q ∈ W) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ z ∈ V, ∀ q ∉ U, (q,z) ∈ D → q ∈ W := by
  let bad : Set X := {z | z ∈ N ∧ ∃ q, q ∉ U ∧ q ∉ W ∧ (q,z) ∈ D}
  have hpBad : p ∉ closure bad := by
    intro hp
    obtain ⟨z,hz,hzp⟩ := mem_closure_iff_seq_limit.mp hp
    choose q hqU hqW hqD using fun n => (hz n).2
    obtain ⟨w,_,φ,hφ,hw⟩ := hK.tendsto_subseq (fun n => hBound (hz n).1 (hqD n))
    have hGraph : (w,p) ∈ closure D := mem_closure_of_tendsto
      (hw.prodMk_nhds (hzp.comp hφ.tendsto_atTop)) (Eventually.of_forall (fun n => hqD (φ n)))
    have hwU : w ∈ Uᶜ := hU.isClosed_compl.mem_of_tendsto hw (Eventually.of_forall (fun n => hqU (φ n)))
    have hwW : w ∈ Wᶜ := hW.isClosed_compl.mem_of_tendsto hw (Eventually.of_forall (fun n => hqW (φ n)))
    exact hwW (hExclusion w hwU hGraph)
  refine ⟨(N ∩ W) ∩ (closure bad)ᶜ,(hN.inter hW).inter isClosed_closure.isOpen_compl,
    ⟨⟨hpN,hpW⟩,hpBad⟩,fun _ hz => hz.1.2,?_⟩
  intro z hz q hqU hqD
  by_contra hqW
  exact hz.2 (subset_closure (show z ∈ bad from ⟨hz.1.1,q,hqU,hqW,hqD⟩))

theorem towards_marked_slice_closed_speed {A : Wait} {C : ℝ} (hC : 0 ≤ C)
    (hSpeed : CausalSpeedBound A C) {q z : Four} (hqz : (q,z) ∈ closure (towardsMarkedSliceGraph A)) :
    q.1 ∈ uIcc A.time z.1 ∧ dist q.2 z.2 ≤ C * |z.1-A.time| := by
  let bound : Set (Four × Four) := {x | min A.time x.2.1 ≤ x.1.1} ∩
    {x | x.1.1 ≤ max A.time x.2.1} ∩ {x | dist x.1.2 x.2.2 ≤ C * |x.2.1-A.time|}
  have hClosed : IsClosed bound :=
    ((isClosed_le (continuous_const.min continuous_snd.fst) continuous_fst.fst).inter
      (isClosed_le continuous_fst.fst (continuous_const.max continuous_snd.fst))).inter
      (isClosed_le (continuous_fst.snd.dist continuous_snd.snd)
        (continuous_const.mul (continuous_snd.fst.sub continuous_const).abs))
  have hSub : towardsMarkedSliceGraph A ⊆ bound := by
    intro x hx
    obtain ⟨hSlice,hReach⟩ | ⟨hSlice,hReach⟩ := hx.2
    · obtain ⟨ht,hv⟩ := reaches_of_speed_bound hSpeed hReach
      refine ⟨⟨(min_le_left _ _).trans hSlice,ht.trans (le_max_right _ _)⟩,?_⟩
      change dist x.1.2 x.2.2 ≤ C * |x.2.1-A.time|
      rw [dist_eq_norm, norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr (hSlice.trans ht))]
      exact hv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hSlice _) hC)
    · obtain ⟨ht,hv⟩ := reaches_of_speed_bound hSpeed hReach
      refine ⟨⟨(min_le_right _ _).trans ht,hSlice.trans (le_max_left _ _)⟩,?_⟩
      change dist x.1.2 x.2.2 ≤ C * |x.2.1-A.time|
      rw [dist_eq_norm, abs_of_nonpos (sub_nonpos.mpr (ht.trans hSlice)), neg_sub]
      exact hv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hSlice _) hC)
  exact closure_minimal hSub hClosed hqz

/-- Closed causal segments toward the mark from nearby points have exterior
endpoints in a prescribed open neighborhood if this holds at their limit. -/
theorem exterior_trap_of_closed_causal_past_in {A : Wait} {U W : Set Four} {p : Four}
    {C : ℝ} (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C)
    (hU : IsOpen U) (hW : IsOpen W) (hpW : p ∈ W)
    (hExclusion : ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W) :
    ∃ V : Set Four, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ z ∈ V, ∀ q ∉ U, (q,z) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W := by
  let N : Set Four := Ioo (p.1-1) (p.1+1) ×ˢ ball p.2 1
  let K : Set Four := Icc (min A.time (p.1-1)) (max A.time (p.1+1)) ×ˢ
    closedBall p.2 (C * (|p.1-A.time|+1)+1)
  have hN : IsOpen N := isOpen_Ioo.prod isOpen_ball
  have hpN : p ∈ N := ⟨⟨sub_lt_self _ zero_lt_one,lt_add_of_pos_right _ zero_lt_one⟩,
    mem_ball_self zero_lt_one⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  apply exterior_trap_of_local_compactness hU hW hpN hN hpW hK
  · intro q z hz hqz
    obtain ⟨hqT,hqSpace⟩ := towards_marked_slice_closed_speed hC hSpeed hqz
    have hz1 : |z.1-p.1| < 1 := abs_lt.mpr ⟨by linarith only [hz.1.1],by linarith only [hz.1.2]⟩
    have hzAbs : |z.1-A.time| ≤ |p.1-A.time|+1 :=
      (abs_sub_le z.1 p.1 A.time).trans (by linarith only [hz1])
    refine ⟨⟨(min_le_min_left _ hz.1.1.le).trans hqT.1,
      hqT.2.trans (max_le_max_left _ hz.1.2.le)⟩,?_⟩
    change dist q.2 p.2 ≤ C * (|p.1-A.time|+1)+1
    exact (dist_triangle _ z.2 _).trans (add_le_add
      (hqSpace.trans (mul_le_mul_of_nonneg_left hzAbs hC)) hz.2.le)
  · intro q hq hqp
    exact hExclusion q hq (by simpa only [closure_closure] using hqp)

/-- At an exterior extremum, the coordinate speed bound confines nearby
exterior causal segments toward the mark in any prescribed neighborhood. -/
theorem exterior_trap_of_closed_causal_extremum {A : Wait} {U W : Set Four} {p : Four}
    {C : ℝ} (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C)
    (hU : IsOpen U) (hW : IsOpen W) (hpW : p ∈ W)
    (hExtremum : ∀ q ∉ U, (q,p) ∈ closure (towardsMarkedSliceGraph A) → q = p) :
    ∃ V : Set Four, IsOpen V ∧ p ∈ V ∧ V ⊆ W ∧
      ∀ z ∈ V, ∀ q ∉ U, (q,z) ∈ closure (towardsMarkedSliceGraph A) → q ∈ W :=
  exterior_trap_of_closed_causal_past_in hC hSpeed hU hW hpW
    (fun q hq hqp => (hExtremum q hq hqp).symm ▸ hpW)

end QG.Scalar.Geometry
