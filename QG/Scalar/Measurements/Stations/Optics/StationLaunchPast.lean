import QG.Scalar.Measurements.Stations.Optics.SourceGreenSupport
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSum

/-! A single compact Ward source can be read on every earlier nonnegative
command interval. The same closed past controls all four slice supports. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Canonical.StationPlacement QG.Scalar.Geometry Fields

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ L t σ : ℝ} {D : Diamond e b z} {χ : Test} {θ : Param}
  {J R V : Source}

def stationLaunchPast (D : Diamond e b z) (J : Source) : Set Four :=
  {p | ∃ q ∈ locus J, (p,q) ∈ closure (futureReachGraph (stationConeWait D))}

private theorem stationLaunchPast_closed (hJ : completeIn D J) :
    IsClosed (stationLaunchPast D J) := by
  have hK : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  have he : ∀ᶠ r in 𝓝 p, ∀ q ∈ locus J,
      (r,q) ∉ closure (futureReachGraph (stationConeWait D)) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    exact isClosed_closure.isOpen_compl.mem_nhds (fun h => hp ⟨q,hq,h⟩)
  exact he.mono fun _ hr ⟨q,hq,h⟩ => hr q hq h

private theorem stationLaunch_closed_speed {E : Type*} [NormedAddCommGroup E] {C : ℝ}
    {A : Set ((ℝ × E) × (ℝ × E))}
    (hA : ∀ r ∈ A, ‖r.2.2-r.1.2‖ ≤ C*(r.2.1-r.1.1))
    {p q : ℝ × E} (h : (p,q) ∈ closure A) :
    dist p.2 q.2 ≤ C*(q.1-p.1) := by
  have hd : Continuous (fun r : (ℝ × E) × (ℝ × E) => ‖r.2.2-r.1.2‖) :=
    (continuous_snd.snd.sub continuous_fst.snd).norm
  have hc : Continuous (fun r : (ℝ × E) × (ℝ × E) => C*(r.2.1-r.1.1)) :=
    continuous_const.mul (continuous_snd.fst.sub continuous_fst.fst)
  rw [dist_comm,dist_eq_norm]
  exact closure_minimal (fun r hr => hA r hr) (isClosed_le hd hc) h

/-- The coordinate speed estimate survives closure of the reach graph. -/
theorem stationLaunchPast_speed {C : ℝ}
    (hSpeed : CausalSpeedBound (stationConeWait D) C)
    {p : Four} (hp : p ∈ stationLaunchPast D J) :
    ∃ q ∈ locus J, dist p.2 q.2 ≤ C*(q.1-p.1) := by
  obtain ⟨q,hq,h⟩ := hp
  refine ⟨q,hq,stationLaunch_closed_speed ?_ h⟩
  exact fun r hr => (reaches_of_speed_bound hSpeed (show Reaches D.g D.slab r.1 r.2 from hr)).2

private theorem stationLaunchPast_collar (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    (hJ : completeIn D J) (ht : 0 ≤ t-σ) (hs : Icc (t-σ) (t+σ) ⊆ D.slab) :
    (∀ u ∈ Icc (t-σ) (t+σ), IsCompact {y | (u,y) ∈ stationLaunchPast D J}) ∧
    ∃ ε > (0:ℝ), ∀ u ∈ Icc (t-σ) (t+σ), u ∈ D.slab ∧
      ∀ y : Space3, (u,y) ∈ stationLaunchPast D J → ball (u,y) ε ⊆ D.domain := by
  let I := Icc (t-σ) (t+σ)
  let K := (Prod.fst ⁻¹' I) ∩ stationLaunchPast D J
  have hInside : K ⊆ D.domain := by
    rintro p ⟨hp,q,hq,hcl⟩
    have ht' : p.1 ∈ I := hp
    exact h.upper hz hI hT (hs ht') (ht.trans ht'.1) (h.predecessor (hs ht') (hJ.2 hq) hcl)
  let B := closedBall (0:Space3) (9*D.future)
  have hBound (p : Four) (hp : p ∈ K) : p.2 ∈ B := by
    have hd := hInside hp
    rw [D.diamond] at hd
    have hReach : Reaches D.g D.slab p (D.future,0) := (interior_subset hd).2
    have hVel := (reaches_of_speed_bound h.speed hReach).2
    have hpos := ht.trans (show p.1 ∈ I from hp.1).1
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    exact hVel.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hpos) (by norm_num))
  have hClosed := stationLaunchPast_closed hJ
  have hB : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact K := (isCompact_Icc.prod hB).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter hClosed)
    (fun p hp => ⟨hp.1,hBound p hp⟩)
  obtain ⟨ε,hε,hThick⟩ := hK.exists_thickening_subset_open (stationCone_open D) hInside
  refine ⟨fun u hu => ?_,ε,hε,fun u hu => ⟨hs hu,fun y hy =>
    (ball_subset_thickening (show (u,y) ∈ K from ⟨hu,hy⟩) ε).trans hThick⟩⟩
  exact hB.of_isClosed_subset (hClosed.preimage (continuous_const.prodMk continuous_id))
    (fun y hy => hBound (u,y) ⟨hu,hy⟩)

private theorem stationLaunch_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Four → E} {u : ℝ} {K : Set Space3} (hK : IsClosed K)
    (hg : ∀ y ∉ K, ∀ᶠ p in 𝓝 (u,y), F p = 0) :
    tsupport (fun y => F (u,y)) ⊆ K ∧
    tsupport (fun y => deriv (fun s => F (s,y)) u) ⊆ K := by
  constructor
  · refine closure_minimal ?_ hK
    intro y hy
    by_contra hn
    exact hy (hg y hn).self_of_nhds
  · refine closure_minimal ?_ hK
    intro y hy
    by_contra hn
    have hLine : Tendsto (fun s : ℝ => (s,y)) (𝓝 u) (𝓝 (u,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have he : (fun s => F (s,y)) =ᶠ[𝓝 u] fun _ => 0 := hLine.eventually (hg y hn)
    exact hy (he.deriv_eq.trans (deriv_const u (0:E)))

theorem stationLaunchPast_jets (h : StationConeControl D) (hJ : completeIn D J)
    (hR : Green c D.g D.field D.slab J R true)
    (hV : Green c D.g D.field D.slab J V false)
    {u : ℝ} (hu : u ∈ D.slab) (hlate : ∀ q ∈ locus J, u < q.1) :
    sliceJets (V-R) u {y | (u,y) ∈ stationLaunchPast D J} := by
  let K := {y | (u,y) ∈ stationLaunchPast D J}
  have hc := stationLaunchPast_closed hJ
  have hK : IsClosed K := hc.preimage (continuous_const.prodMk continuous_id)
  have hL : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
  have hZero (y : Space3) (hy : y ∉ K) :
      ∀ᶠ p in 𝓝 (u,y), (V.1 p,V.2 p) = (0 : Tensor × ℝ) ∧
        (R.1 p,R.2 p) = (0 : Tensor × ℝ) := by
    have hAfter : ∀ᶠ p in 𝓝 (u,y), ∀ q ∈ locus J, p.1 < q.1 := by
      apply hL.eventually_forall_of_forall_eventually
      intro q hq
      exact (isOpen_lt continuous_fst.fst continuous_snd.fst).mem_nhds (hlate q hq)
    have hd : ∀ᶠ p : Four in 𝓝 (u,y), p.1 ∈ D.slab :=
      continuous_fst.continuousAt.preimage_mem_nhds (D.regular.1.mem_nhds hu)
    filter_upwards [hd,hAfter,hc.isOpen_compl.mem_nhds hy] with p hp hA hOut
    constructor
    · by_contra hn
      obtain ⟨q,hq,hReach⟩ := (hV.2 p hp).2.2 hn
      exact hOut ⟨q,hq,subset_closure hReach⟩
    · by_contra hn
      obtain ⟨q,hq,hReach⟩ := (hR.2 p hp).2.2 hn
      exact (hA q hq).not_ge (reaches_of_speed_bound h.speed
        (show Reaches D.g D.slab q p from hReach)).1
  obtain ⟨h₁,h₃⟩ := stationLaunch_slice (u := u) (F := (V-R).1) hK (fun y hy =>
    (hZero y hy).mono fun _ hp => sub_eq_zero.mpr (congrArg Prod.fst (hp.1.trans hp.2.symm)))
  obtain ⟨h₂,h₄⟩ := stationLaunch_slice (u := u) (F := (V-R).2) hK (fun y hy =>
    (hZero y hy).mono fun _ hp => sub_eq_zero.mpr (congrArg Prod.snd (hp.1.trans hp.2.symm)))
  exact ⟨h₁,h₂,h₃,h₄⟩

/-- Use the supplied dual amplitude and the actual signed Green witnesses.
The formula retains the entire past so the reader can use the speed bound. -/
theorem stationLaunchPast_axis (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    {H : Harmonics} {C : ℝ} (X : Inverse H D true C)
    (hJ : completeIn D J) {f : Amp} (hf : Amplitude f) (hDual : initialDual D J f)
    (ht : 0 ≤ t-σ) (hs : Icc (t-σ) (t+σ) ⊆ D.slab)
    (hlate : ∀ q ∈ locus J, t+σ < q.1) (S : History → Tangent) (L : ℝ) :
    ∃ U : CompactAxis D S L t σ,
      U.axis = dilate L ((S [(z,t)]).direct f) ∧
      U.footprint = (fun u => {y | (u,y) ∈ stationLaunchPast D J}) ∧
      StationLaunchClearance U ∧ StationLaunchWitness U J := by
  obtain ⟨hCompact,hClear⟩ := stationLaunchPast_collar h hz hI hT hJ ht hs
  obtain ⟨R,V,hR,hV,_⟩ := (X.trace J hJ).2.1
  let K := fun u => {y | (u,y) ∈ stationLaunchPast D J}
  have hJets : ∀ u ∈ Icc (t-σ) (t+σ), sliceJets (V-R) u (K u) :=
    fun u hu => stationLaunchPast_jets h hJ hR hV (hs hu) (fun q hq => hu.2.trans_lt (hlate q hq))
  exact ⟨⟨dilate L ((S [(z,t)]).direct f), K, hCompact,
    J,f,hJ,hf,hDual,EventuallyEq.rfl,R,V,hR,hV,hJets⟩,rfl,rfl,hClear,
    f,hJ,hf,hDual,EventuallyEq.rfl,R,V,hR,hV,hJets⟩

end QG.Scalar.Measurements.Stations
