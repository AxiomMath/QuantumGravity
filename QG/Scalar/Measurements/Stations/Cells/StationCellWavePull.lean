import QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet

/-! Smooth support of the conformal residual and its expression in physical time. -/

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private wavePartial wavePartial_time wavePartial_space wavePartial_smooth
  wavePartial_comm wavePartial_eventuallyZero waveOp_eq_partials
  from QG.Scalar.Measurements.Stations.Cells.StationCellWaveJet

theorem stationCellWaveOp_smooth {V w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hV : ∀ z ∈ tsupport w, ContDiffAt ℝ ∞ V z) :
    ContDiff ℝ ∞ (stationCellWaveOp V w) ∧ tsupport (stationCellWaveOp V w) ⊆ tsupport w := by
  have hOff {z : ℝ × ℝ} (hz : z ∉ tsupport w) : stationCellWaveOp V w =ᶠ[𝓝 z] 0 := by
    have hZero : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have hMixed := wavePartial_eventuallyZero (wavePartial_eventuallyZero hZero (1,0)) (0,1)
    have hSecond := wavePartial_eventuallyZero (wavePartial_eventuallyZero hZero (0,1)) (0,1)
    rw [waveOp_eq_partials hw]
    filter_upwards [hZero, hMixed, hSecond] with y hy hm hs
    change w y = 0 at hy
    change wavePartial (0,1) (wavePartial (1,0) w) y = 0 at hm
    change wavePartial (0,1) (wavePartial (0,1) w) y = 0 at hs
    simp only [hy, hm, hs, mul_zero, add_zero, neg_zero, Pi.zero_apply]
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, fun z hz => ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport w
    · have hMixed := wavePartial_smooth (wavePartial_smooth hw (1,0)) (0,1)
      have hSecond := wavePartial_smooth (wavePartial_smooth hw (0,1)) (0,1)
      rw [waveOp_eq_partials hw]
      exact ((contDiffAt_const.mul hMixed.contDiffAt).add hSecond.contDiffAt).neg.add
        ((hV z hz).mul hw.contDiffAt)
    · exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const (hOff hz)
  · by_contra hn
    exact (notMem_tsupport_iff_eventuallyEq.mpr (hOff hn)) hz

private theorem wavePull_time {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s x : ℝ) :
    deriv (fun t => f (t+x,x)) s = wavePartial (1,0) f (s+x,x) :=
  ((hf.differentiable (by simp) (s+x,x)).hasFDerivAt.comp_hasDerivAt s
    (((hasDerivAt_id' s).add_const x).prodMk (hasDerivAt_const s x))).deriv

private theorem wavePull_space {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s x : ℝ) :
    deriv (fun y => f (s+y,y)) x = wavePartial (1,1) f (s+x,x) := by
  have hLine : HasDerivAt (fun y : ℝ => (s+y,y)) (1,1) x :=
    ((hasDerivAt_id' x).const_add s).prodMk (hasDerivAt_id' x)
  exact ((hf.differentiable (by simp) (s+x,x)).hasFDerivAt.comp_hasDerivAt_of_eq
    x hLine rfl).deriv

theorem stationCellWavePull (V : ℝ × ℝ → ℝ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (s x : ℝ) :
    let W := fun z : ℝ × ℝ => w (z.1+z.2,z.2)
    deriv (deriv (fun t => W (t,x))) s - deriv (deriv (fun y => W (s,y))) x +
      V (s+x,x) * W (s,x) = stationCellWaveOp V w (s+x,x) := by
  dsimp only
  have hTime : deriv (fun t => w (t+x,x)) = fun t => wavePartial (1,0) w (t+x,x) :=
    funext fun t => wavePull_time hw t x
  have hSpace : deriv (fun y => w (s+y,y)) = fun y => wavePartial (1,1) w (s+y,y) :=
    funext fun y => wavePull_space hw s y
  rw [hTime, hSpace, wavePull_time (wavePartial_smooth hw (1,0)),
    wavePull_space (wavePartial_smooth hw (1,1)), waveOp_eq_partials hw]
  have hDirection (f : ℝ × ℝ → ℝ) : wavePartial (1,1) f =
      wavePartial (1,0) f + wavePartial (0,1) f := by
    funext z
    change fderiv ℝ f z (1,1) = fderiv ℝ f z (1,0) + fderiv ℝ f z (0,1)
    rw [show ((1,1) : ℝ × ℝ) = (1,0)+(0,1) by ext <;> simp, map_add]
  have hLinear (v : ℝ × ℝ) : wavePartial v (wavePartial (1,0) w + wavePartial (0,1) w)
      (s+x,x) = wavePartial v (wavePartial (1,0) w) (s+x,x) +
        wavePartial v (wavePartial (0,1) w) (s+x,x) := by
    change fderiv ℝ (wavePartial (1,0) w + wavePartial (0,1) w) (s+x,x) v =
      fderiv ℝ (wavePartial (1,0) w) (s+x,x) v + fderiv ℝ (wavePartial (0,1) w) (s+x,x) v
    rw [fderiv_add
      ((wavePartial_smooth hw (1,0)).differentiable (by simp) (s+x,x))
      ((wavePartial_smooth hw (0,1)).differentiable (by simp) (s+x,x))]
    rfl
  rw [hDirection w, hDirection (wavePartial (1,0) w + wavePartial (0,1) w),
    Pi.add_apply, hLinear (1,0), hLinear (0,1), wavePartial_comm hw (1,0) (0,1)]
  ring

end QG.Scalar.Measurements.Stations
