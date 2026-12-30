import QG.Scalar.Measurements.Stations.Waves.StationWavePath
import QG.Scalar.Measurements.Stations.Waves.StationWaveSeam

/-! A closed-cone field gives strong radial time jets on the strip past the trace support. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_succ stationWaveTime_angular_regular
  from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

private theorem stationWaveStrong_time_congr {Y Z : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : Y =ᶠ[𝓝 p] Z) (i : ℕ) : stationWaveTime Y i =ᶠ[𝓝 p] stationWaveTime Z i := by
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  change Y =ᶠ[𝓝 q] Z at hq
  have hSlice : Tendsto (fun s : ℝ => (s,q.2)) (𝓝 q.1) (𝓝 q) :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact (hq.comp_tendsto hSlice).iteratedDeriv_eq i

/-- The zero exterior on the strip yields jointly (C^1) time jets and a strong (L^2) path. -/
theorem StationWaveField.strong {b t r : ℝ} {d : ℕ} {V Y : ℝ × ℝ → ℝ}
    {F : ℕ → ℝ → ℝ} (h : StationWaveField b t (d+1) V Y F) (hr : 0 ≤ r)
    (hs : ∀ i ≤ d+1, ∀ x : ℝ, r < x → F i x = 0) :
    let S := Ioo t (b-r)
    let Z := stationWaveInside b Y
    (∀ s ∈ S, ∀ x : ℝ, 0 ≤ x → ∀ i ≤ d, ContDiffAt ℝ 1 (stationWaveTime Z i) (s,x)) ∧
    ∃ U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ), ∀ j ≤ d+1,
      ContinuousOn (U j) S ∧
      (∀ s ∈ S, ⇑(U j s) =ᵐ[volume] fun x => if 0 < x then stationWaveTime Z j (s,x) else 0) ∧
      (j < d+1 → ∀ s ∈ S, HasDerivAt (U j) (U (j+1) s) s) := by
  intro S Z
  have hSum : Continuous (fun p : ℝ × ℝ => p.1+p.2) := continuous_fst.add continuous_snd
  have hInside {s x : ℝ} (hLt : s+x < b) (i : ℕ) :
      stationWaveTime Z i =ᶠ[𝓝 (s,x)] stationWaveTime Y i :=
    stationWaveStrong_time_congr
      ((hSum.continuousAt.eventually (gt_mem_nhds hLt)).mono fun _ hq => ite_eq_left hq) i
  have hOutside {s x : ℝ} (hGt : b < s+x) (i : ℕ) :
      stationWaveTime Z i =ᶠ[𝓝 (s,x)] (fun _ => 0) := by
    have hGerm : Z =ᶠ[𝓝 (s,x)] (fun _ => 0) :=
      (hSum.continuousAt.eventually (lt_mem_nhds hGt)).mono
        fun _ hq => ite_eq_right (not_lt_of_ge hq.le)
    have hZero : stationWaveTime (fun _ => 0) i = (fun _ => 0) := by
      funext p
      simp [stationWaveTime]
    rw [← hZero]
    exact stationWaveStrong_time_congr hGerm i
  have hAxis (s : ℝ) (hsS : s ∈ S) (i : ℕ) (hi : i ≤ d+1) :
      ContDiffAt ℝ 1 (stationWaveTime Z i) (s,0) ∧ stationWaveTime Z i (s,0) = 0 := by
    have hLt : s < b := hsS.2.trans_le (sub_le_self b hr)
    have hGerm := hInside (x := 0) (by simpa only [add_zero] using hLt) i
    obtain ⟨hReg,hVal⟩ := h.axis s ⟨hsS.1.le,hLt.le⟩ i hi
    exact ⟨hReg.congr_of_eventuallyEq hGerm, hGerm.eq_of_nhds.trans hVal⟩
  have hRegular (s : ℝ) (hsS : s ∈ S) (x : ℝ) (hx : 0 ≤ x) (i : ℕ) (hi : i ≤ d) :
      ContDiffAt ℝ 1 (stationWaveTime Z i) (s,x) := by
    rcases eq_or_lt_of_le hx with hx | hx
    · subst x
      exact (hAxis s hsS i (hi.trans (Nat.le_succ d))).1
    rcases lt_trichotomy (s+x) b with hp | hp | hp
    · have hY : ContDiffAt ℝ (↑(1+i) : WithTop ℕ∞) Y (s,x) :=
        (h.regular (s,x) hsS.1.le hp.le hx).of_le
        (by exact_mod_cast (show 1+i ≤ (d+1)+2 by omega))
      exact (stationWaveTime_regular i 1 hY).congr_of_eventuallyEq (hInside hp i)
    · have hFace : b-x = s := by linarith only [hp]
      have hxMem : x ∈ Ioo r (b-t) := by
        constructor
        · linarith only [hp, hsS.2]
        · linarith only [hp, hsS.1]
      have hZero : ∀ᶠ y in 𝓝 x, ∀ j ≤ d+1, stationWaveTime Y j (b-y,y) = 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hxMem] with y hy
        intro j hj
        exact (h.trace y ⟨hr.trans_lt hy.1,hy.2.le⟩ j hj).trans (hs j hj y hy.1)
      have hY : ContDiffAt ℝ (↑(d+2) : WithTop ℕ∞) Y (b-x,x) := by
        rw [hFace]
        exact (h.regular (s,x) hsS.1.le hp.le hx).of_le
          (by exact_mod_cast (show d+2 ≤ (d+1)+2 by omega))
      simpa only [hFace] using (stationWaveSeam hY hZero i hi).1
    · exact contDiffAt_const.congr_of_eventuallyEq (hOutside hp i)
  refine ⟨hRegular, stationWavePath (R := b-t) isOpen_Ioo ?_ ?_ ?_ ?_⟩
  · intro j hj p hp
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact (hRegular p.1 hp.1 p.2 hp.2 j (Nat.le_of_lt_succ hj)).continuousAt.continuousWithinAt
    · rw [stationWaveTime_succ]
      have hLast := stationWaveTime_angular_regular 0 (hRegular p.1 hp.1 p.2 hp.2 d le_rfl)
      exact hLast.continuousAt.continuousWithinAt
  · intro j hj s hsS
    exact (hAxis s hsS j hj).2
  · intro j _ s hsS x hx
    exact (hOutside (by linarith only [hsS.1,hx]) j).eq_of_nhds
  · intro j hj s hsS x hx
    have hSlice := (hRegular s hsS x hx.le j (Nat.le_of_lt_succ hj)).comp s
      (contDiffAt_id.prodMk contDiffAt_const)
    rw [stationWaveTime_succ]
    exact hSlice.differentiableAt_one.hasDerivAt

end QG.Scalar.Measurements.Stations
