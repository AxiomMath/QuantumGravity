import QG.Scalar.Geometry.Spacetime.CausalSeedPaths
import QG.Scalar.Geometry.Spacetime.VerticalSliceTrace

/-! Speed-controlled attached neighborhoods inside prescribed open patches. -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- A bound for the spatial coordinate speed of every future causal tangent
on a wait. -/
def CausalSpeedBound (A : Wait) (C : ℝ) : Prop :=
  ∀ p : Four, p.1 ∈ A.times → ∀ v : Four, 0 ≤ v.1 →
    metricPair (A.metric p) v v ≤ 0 → ‖v.2‖ ≤ C * v.1

/-- Causal time lines give access to the marked slice at fixed space. -/
def VerticalCausality (A : Wait) : Prop :=
  ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) ≤ 0

/-- The time lines define causal pieces on an order-connected strip. -/
theorem vertical_reaches {A : Wait} (hI : OrdConnected A.times) (hV : VerticalCausality A)
    {s t : ℝ} (hs : s ∈ A.times) (ht : t ∈ A.times) (hst : s ≤ t) (r : Space3) :
    Reaches A.metric A.times (s,r) (t,r) := by
  apply Relation.ReflTransGen.single
  let f : ℝ → Four := fun a => (s + (t-s) * a,r)
  have hD (a : ℝ) : HasDerivAt f ((t-s),0) a := by
    have he := (hasDerivAt_const a s).fun_add ((hasDerivAt_id a).const_mul (t-s))
    exact (by simpa only [id_eq, mul_one, zero_add] using he :
      HasDerivAt (fun a => s + (t-s) * a) (t-s) a).prodMk (hasDerivAt_const a r)
  refine ⟨f, by simp [f], by simp [f], ?_, fun a ha => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk contDiff_const
  have hfa : (f a).1 ∈ A.times := hI.out hs ht ⟨by dsimp [f]; nlinarith only [ha.1,hst],
    by dsimp [f]; nlinarith only [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hst)]⟩
  have hscale : metricPair (A.metric (f a)) ((t-s),0) ((t-s),0) =
      (t-s)^2 * metricPair (A.metric (f a)) (1,0) (1,0) := by
    have he : ((t-s), (0 : Space3)) = (t-s) • ((1,0) : Four) := by simp
    rw [he]
    simp only [metricPair, ← coordinate_apply, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [(hD a).deriv]
  exact ⟨hfa, sub_nonneg.mpr hst, hscale ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hV _ hfa)⟩

theorem CausallyAttached.mem_of_towards_slice {A : Wait} {O : Set Space3} {U : Set Four}
    (h : CausallyAttached A O ∅ U) {p q : Four} (hp : p ∈ U) (hq : q.1 ∈ A.times)
    (hTo : (A.time ≤ q.1 ∧ Reaches A.metric A.times q p) ∨
      (q.1 ≤ A.time ∧ Reaches A.metric A.times p q)) : q ∈ U := by
  simpa using h.towardsSlice p hp q hq hTo

theorem CausallyAttached.time_mem {A : Wait} {O : Set Space3} {U V : Set Four}
    (h : CausallyAttached A O U V) {p : Four} (hp : p ∈ V) : p.1 ∈ A.times :=
  (interior_subset (h.inside hp)).1

theorem CausallyAttached.vertical_mark_mem {A : Wait} {O : Set Space3} {U : Set Four}
    (h : CausallyAttached A O ∅ U) (hI : OrdConnected A.times) (hV : VerticalCausality A)
    {p : Four} (hp : p ∈ U) : (A.time,p.2) ∈ U ∧ p.2 ∈ O := by
  have hTo : Reaches A.metric A.times (A.time,p.2) p ∨ Reaches A.metric A.times p (A.time,p.2) :=
    (le_total A.time p.1).imp
      (fun hle => vertical_reaches hI hV A.time_mem (h.time_mem hp) hle p.2)
      (fun hle => vertical_reaches hI hV (h.time_mem hp) A.time_mem hle p.2)
  exact ⟨h.mem_of_towards_slice hp A.time_mem (hTo.imp (fun h => ⟨le_rfl,h⟩) (fun h => ⟨le_rfl,h⟩)),
    (interior_subset (h.inside hp)).2 p.2 hTo⟩

/-- The speed-controlled attached neighborhoods form a neighborhood basis
at the marked slice, inside every specified open ambient neighborhood. -/
theorem causal_neighborhood_inside {A : Wait} (hTimes : IsOpen A.times)
    (hI : OrdConnected A.times) (hVert : VerticalCausality A)
    {C : ℝ} (hC : CausalSpeedBound A C)
    {O : Set Space3} (hO : IsOpen O) {r : Space3} (hr : r ∈ O)
    {S : Set Four} (hS : IsOpen S) (hrS : (A.time,r) ∈ S) :
    ∃ U : Set Four, IsOpen U ∧ (A.time,r) ∈ U ∧ U ⊆ S ∧ CausallyAttached A O ∅ U := by
  obtain ⟨I,X,hIO,ht,hXO,hx,hProd⟩ := mem_nhds_prod_iff'.mp (hS.mem_nhds hrS)
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hIO A.time ht
  let J := Ioo (A.time-ε) (A.time+ε)
  have htJ : A.time ∈ J := ⟨by linarith, by linarith⟩
  have hJI : J ⊆ I := by
    intro t ht'
    apply hBall
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩
  obtain ⟨U,hU,hrU,hAtt⟩ := causal_neighborhood_of_speed hTimes hC (hXO.inter hO) ⟨hx,hr⟩
  let V := U ∩ (Prod.fst ⁻¹' J)
  refine ⟨V, hU.inter (isOpen_Ioo.preimage continuous_fst), ⟨hrU,htJ⟩, ?_, ⟨?_,?_⟩⟩
  · intro p hp
    exact hProd ⟨hJI hp.2, (hAtt.vertical_mark_mem hI hVert hp.1).2.1⟩
  · have hsub : development A.metric A.times A.time (X ∩ O) ⊆ development A.metric A.times A.time O :=
      fun _ hp => ⟨hp.1, fun y hy => (hp.2 y hy).2⟩
    intro p hp
    exact interior_mono hsub (hAtt.inside hp.1)
  · intro p hp q hq hTo
    refine Or.inr ⟨hAtt.mem_of_towards_slice hp.1 hq hTo, ?_⟩
    rcases hTo with hTo|hTo
    · exact ordConnected_Ioo.out htJ hp.2 ⟨hTo.1, (reaches_of_speed_bound hC hTo.2).1⟩
    · exact ordConnected_Ioo.out hp.2 htJ ⟨(reaches_of_speed_bound hC hTo.2).1, hTo.1⟩

end QG.Scalar.Geometry
