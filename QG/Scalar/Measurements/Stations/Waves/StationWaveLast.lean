import QG.Scalar.Measurements.Stations.Waves.StationWaveStrip

/-! Slice regularity of the last time jet away from the moving rim. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ stationWaveTime_angular_regular stationWaveTime_slice
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- The last cut derivative belongs to radial Lebesgue `L²` and agrees with
the time derivative of the preceding jet almost everywhere in the radius. -/
theorem StationWaveField.last {b t : ℝ} {d : ℕ} {V Y : ℝ × ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} (h : StationWaveField b t d V Y F)
    (s : ℝ) (hs : s ∈ Ioo t b) :
    let G := fun j u x => if 0 < x ∧ u+x < b then stationWaveTime Y j (u,x) else 0
    (∀ j, G j s =ᵐ[volume] fun x => if 0 < x then
      stationWaveTime (stationWaveInside b Y) j (s,x) else 0) ∧
    MemLp (G (d+1) s) 2 volume ∧
    ∀ᵐ x ∂volume, ContinuousAt (fun u => G (d+1) u x) s ∧
      HasDerivAt (fun u => G d u x) (G (d+1) s x) s := by
  intro G
  have hRegular (x : ℝ) (hx : x ∈ Icc 0 (b-s)) :
      ContDiffAt ℝ 1 (stationWaveTime Y d) (s,x) := by
    rcases eq_or_lt_of_le hx.1 with hzero | hpos
    · subst x
      exact (h.axis s ⟨hs.1.le,hs.2.le⟩ d le_rfl).1
    · have hsum : s+x ≤ b := by linarith only [hx.2]
      have hY : ContDiffAt ℝ (↑(1+d) : WithTop ℕ∞) Y (s,x) :=
        (h.regular (s,x) hs.1.le hsum hpos).of_le
          (by exact_mod_cast (show 1+d ≤ d+2 by omega))
      exact stationWaveTime_regular d 1 hY
  have hJoint (x : ℝ) (hx : x ∈ Icc 0 (b-s)) :
      ContinuousAt (stationWaveTime Y (d+1)) (s,x) := by
    rw [stationWaveTime_succ]
    exact (stationWaveTime_angular_regular 0 (hRegular x hx)).continuousAt
  have hLeft {x : ℝ} (hx : s+x < b) : ∀ᶠ u in 𝓝 s, u+x < b :=
    (continuous_id.add continuous_const).continuousAt.eventually (gt_mem_nhds hx)
  have hRight {x : ℝ} (hx : b < s+x) : ∀ᶠ u in 𝓝 s, b < u+x :=
    (continuous_id.add continuous_const).continuousAt.eventually (lt_mem_nhds hx)
  have hAway : ∀ᵐ x ∂(volume : Measure ℝ), s+x ≠ b := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) (b-s)] with x hx
    exact fun he => hx (by linarith only [he])
  refine ⟨?_,?_,?_⟩
  · intro j
    filter_upwards [hAway] with x hne
    by_cases hx : 0 < x
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hGerm : (fun u => stationWaveInside b Y (u,x)) =ᶠ[𝓝 s] (fun u => Y (u,x)) :=
          (hLeft hlt).mono fun _ hu => ite_eq_left hu
        simpa [G, hx, hlt, stationWaveTime] using (hGerm.iteratedDeriv_eq j).symm
      · have hGerm : (fun u => stationWaveInside b Y (u,x)) =ᶠ[𝓝 s] (fun _ => 0) :=
          (hRight hgt).mono fun _ hu => ite_eq_right (not_lt_of_ge hu.le)
        simpa [G, hx, hgt.not_gt, stationWaveTime] using (hGerm.iteratedDeriv_eq j).symm
    · simp [G, hx]
  · let f := fun x : ℝ => stationWaveTime Y (d+1) (s,x)
    have hc : ContinuousOn f (Icc 0 (b-s)) := fun x hx =>
      ((hJoint x hx).comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have hG : G (d+1) s = (Ioo 0 (b-s)).indicator f := by
      funext x
      have he : (0 < x ∧ s+x < b) ↔ x ∈ Ioo 0 (b-s) := by
        simp only [mem_Ioo]
        rw [add_comm s x, lt_sub_iff_add_lt]
      simp only [G, indicator, ← he, f]
    rw [hG, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    apply (memLp_two_iff_integrable_sq
      ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
    exact ((hc.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · filter_upwards [hAway] with x hne
    by_cases hx : 0 < x
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxc : x ∈ Icc 0 (b-s) := ⟨hx.le, by linarith only [hlt]⟩
        have hGerm (j : ℕ) : (fun u => G j u x) =ᶠ[𝓝 s] (fun u => stationWaveTime Y j (u,x)) :=
          (hLeft hlt).mono fun _ hu => ite_eq_left ⟨hx,hu⟩
        have hPair : ContinuousAt (fun u : ℝ => (u,x)) s :=
          (continuous_id.prodMk continuous_const).continuousAt
        have hCont : ContinuousAt (fun u => stationWaveTime Y (d+1) (u,x)) s := by
          exact (hJoint x hxc).comp_of_eq hPair rfl
        have hDiff : HasDerivAt (fun u => stationWaveTime Y d (u,x))
            (stationWaveTime Y (d+1) (s,x)) s := by
          rw [stationWaveTime_succ]
          exact (stationWaveTime_slice (hRegular x hxc)).differentiableAt_one.hasDerivAt
        rw [(hGerm (d+1)).eq_of_nhds]
        exact ⟨hCont.congr_of_eventuallyEq (hGerm (d+1)), hDiff.congr_of_eventuallyEq (hGerm d)⟩
      · have hGerm (j : ℕ) : (fun u => G j u x) =ᶠ[𝓝 s] (fun _ => 0) :=
          (hRight hgt).mono fun _ hu => ite_eq_right fun hp => hu.not_gt hp.2
        rw [(hGerm (d+1)).eq_of_nhds]
        exact ⟨continuousAt_const.congr_of_eventuallyEq (hGerm (d+1)),
          (hasDerivAt_const s 0).congr_of_eventuallyEq (hGerm d)⟩
    · simpa only [G, hx, false_and, ite_false] using
        And.intro (continuousAt_const (y := (0:ℝ)) (x := s)) (hasDerivAt_const s (0:ℝ))

end QG.Scalar.Measurements.Stations
