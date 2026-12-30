import QG.Scalar.Measurements.Stations.Rays.StationCutCompact
import QG.Scalar.Measurements.Stations.Rays.StationJoinedWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar

/-! Single-slot compact tests densely span the joined cuts with zero exterior. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def stationJoinedSlot {b : ℝ} (hb : 0 < b) (a : Bool)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (i : StationCutSlot S P) (u : StationCutMode b)
    (hu : u ∈ stationCutSpace b hb (order a (stationCutIndex i)))
    (hRim : stationCutRim b u = 0) : StationCutJoined hb a S P := by
  classical
  let V : StationCutList b S P := PiLp.single 2 i u
  have hV : V ∈ stationCutProduct hb a S P := by
    apply (stationCutProduct_mem hb a V).2
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [V, PiLp.single_eq_same] using hu
    · simp only [V, PiLp.single_eq_of_ne _ hj, Submodule.zero_mem]
  refine ⟨(⟨V, hV⟩, 0), (stationCutCollar_mem hb a _).2 fun j => ?_⟩
  change stationCutRim b (V j) = stationCutRim 1 ((0 : StationCutList 1 S P) j)
  rw [PiLp.zero_apply, map_zero]
  by_cases hj : j = i
  · subst j
    simpa only [V, PiLp.single_eq_same] using hRim
  · simp only [V, PiLp.single_eq_of_ne _ hj, map_zero]

theorem stationJoinedCompact {b : ℝ} {hb : 0 < b} {a : Bool}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {z : StationCutJoined hb a S P} (hz : z.val.2 = 0) :
    z ∈ (Submodule.span ℝ {w : StationCutJoined hb a S P |
      StationJoinedTest w ∧ w.val.2 = 0}).topologicalClosure := by
  classical
  let tests : Set (StationCutJoined hb a S P) := {w | StationJoinedTest w ∧ w.val.2 = 0}
  let C := (Submodule.span ℝ tests).topologicalClosure
  have hInside := (stationCutProduct_mem hb a z.val.1.val).1 z.val.1.property
  have hRim (i : StationCutSlot S P) : stationCutRim b (z.val.1.val i) = 0 := by
    have h := (stationCutCollar_mem hb a z.val).1 z.property i
    rw [hz] at h
    change stationCutRim b (z.val.1.val i) = stationCutRim 1 ((0 : StationCutList 1 S P) i) at h
    simpa only [PiLp.zero_apply, map_zero] using h
  let slot (i : StationCutSlot S P) := stationJoinedSlot hb a i (z.val.1.val i) (hInside i) (hRim i)
  have hSlot (i : StationCutSlot S P) : slot i ∈ C := by
    have hApprox := stationCutCompact hb (order a (stationCutIndex i)) (hInside i) (hRim i)
    have hClosure : slot i ∈ closure tests := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨u, hu, hNear⟩ := Metric.mem_closure_iff.mp hApprox ε hε
      obtain ⟨huMem, huRim⟩ := hu.valid hb (order a (stationCutIndex i))
      let w := stationJoinedSlot hb a i u huMem huRim
      refine ⟨w, ⟨Or.inl ⟨⟨i, ?_, ?_⟩, rfl⟩, rfl⟩, ?_⟩
      · change StationCutTest b _ ((PiLp.single 2 i u : StationCutList b S P) i)
        rwa [PiLp.single_eq_same]
      · intro j hj
        change (PiLp.single 2 i u : StationCutList b S P) j = 0
        rw [PiLp.single_eq_of_ne _ hj]
      · change dist (slot i).val w.val < ε
        rw [Prod.dist_eq]
        change max (dist (PiLp.single 2 i (z.val.1.val i) : StationCutList b S P)
          (PiLp.single 2 i u)) (dist (0 : StationCutInside (b := 1) zero_lt_one false S P) 0) < ε
        simpa only [PiLp.dist_single_same, dist_self, max_eq_left dist_nonneg] using hNear
    exact (closure_mono Submodule.subset_span) hClosure
  have hSum : (∑ i : StationCutSlot S P, slot i) = z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply PiLp.ext
      intro j
      simp only [Submodule.coe_sum, Prod.fst_sum]
      change (WithLp.ofLp (∑ i : StationCutSlot S P, (slot i).val.1.val)) j = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      change (∑ i : StationCutSlot S P,
        (PiLp.single 2 i (z.val.1.val i) : StationCutList b S P) j) = z.val.1.val j
      simp only [PiLp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp only [Submodule.coe_sum, Prod.snd_sum]
      change (∑ _ : StationCutSlot S P, (0 : StationCutInside (b := 1) zero_lt_one false S P)) = z.val.2
      simp only [Finset.sum_const_zero, hz]
  rw [← hSum]
  exact C.sum_mem fun i _ => hSlot i

end QG.Scalar.Measurements.Stations
