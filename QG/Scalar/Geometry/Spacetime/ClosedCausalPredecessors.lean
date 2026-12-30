import QG.Scalar.Geometry.Spacetime.BoundaryExteriorTrap

/-! The closed relation toward a marked slice has compact predecessor
sets, with spatial displacement controlled by the actual date difference. -/

noncomputable section
open Set Matrix Metric

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

/-- The norm bound passes to a closed segment with its actual date
difference on the right. In particular a zero date difference forces
both endpoints to coincide. -/
theorem towardsMarkedSliceGraph_closed_displacement {A : Wait} {C : ℝ}
    (hSpeed : CausalSpeedBound A C) {r p : Four}
    (hrp : (r,p) ∈ closure (towardsMarkedSliceGraph A)) :
    dist r.2 p.2 ≤ C * |p.1-r.1| := by
  let D : Set (Four × Four) := {z | dist z.1.2 z.2.2 ≤ C * |z.2.1-z.1.1|}
  have hD : IsClosed D := isClosed_le (continuous_fst.snd.dist continuous_snd.snd)
    (continuous_const.mul (continuous_snd.fst.sub continuous_fst.fst).abs)
  apply closure_minimal _ hD hrp
  intro z hz
  obtain ⟨_,h⟩ | ⟨_,h⟩ := hz.2
  · obtain ⟨ht,hs⟩ := reaches_of_speed_bound hSpeed h
    change dist z.1.2 z.2.2 ≤ C * |z.2.1-z.1.1|
    rw [dist_comm,dist_eq_norm,abs_of_nonneg (sub_nonneg.mpr ht)]
    exact hs
  · obtain ⟨ht,hs⟩ := reaches_of_speed_bound hSpeed h
    change dist z.1.2 z.2.2 ≤ C * |z.2.1-z.1.1|
    rw [dist_eq_norm,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub]
    exact hs

/-- A strict predecessor lies closer to the marked date in absolute time.
This holds for both directions and includes arbitrary signed dates. -/
theorem towardsMarkedSliceGraph_closed_date_lt {A : Wait} {C : ℝ} (hC : 0 ≤ C)
    (hSpeed : CausalSpeedBound A C) {r p : Four}
    (hrp : (r,p) ∈ closure (towardsMarkedSliceGraph A)) (hne : r ≠ p) :
    |r.1-A.time| < |p.1-A.time| := by
  have hDate := (towards_marked_slice_closed_speed hC hSpeed hrp).1
  have hDiff : r.1 ≠ p.1 := by
    intro he
    apply hne
    apply Prod.ext he
    apply dist_le_zero.mp
    simpa only [he,sub_self,abs_zero,mul_zero] using
      towardsMarkedSliceGraph_closed_displacement hSpeed hrp
  rcases le_total A.time p.1 with h | h
  · rw [uIcc_of_le h] at hDate
    rw [abs_of_nonneg (sub_nonneg.mpr hDate.1),abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_lt_sub_right (lt_of_le_of_ne hDate.2 hDiff) _
  · rw [uIcc_comm,uIcc_of_le h] at hDate
    rw [abs_of_nonpos (sub_nonpos.mpr hDate.2),abs_of_nonpos (sub_nonpos.mpr h),neg_sub,neg_sub]
    exact sub_lt_sub_left (lt_of_le_of_ne hDate.1 hDiff.symm) _

/-- All closed predecessors toward the mark form a compact subset of the
ambient coordinate space. -/
theorem isCompact_towardsMarkedSliceGraph_closed_predecessors {A : Wait} {C : ℝ}
    (hC : 0 ≤ C) (hSpeed : CausalSpeedBound A C) (p : Four) :
    IsCompact {r | (r,p) ∈ closure (towardsMarkedSliceGraph A)} := by
  have hClosed : IsClosed {r : Four | (r,p) ∈ closure (towardsMarkedSliceGraph A)} :=
    isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  have hK : IsCompact (uIcc A.time p.1 ×ˢ closedBall p.2 (C * |p.1-A.time|)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  exact hK.of_isClosed_subset hClosed fun _ hr => towards_marked_slice_closed_speed hC hSpeed hr

/-- A point in the strip is its own predecessor, on either side of the mark. -/
theorem self_mem_towardsMarkedSliceGraph {A : Wait} {p : Four} (hp : p.1 ∈ A.times) :
    (p,p) ∈ towardsMarkedSliceGraph A :=
  ⟨hp,(le_total A.time p.1).imp (fun h => ⟨h,.refl⟩) (fun h => ⟨h,.refl⟩)⟩

end QG.Scalar.Geometry
