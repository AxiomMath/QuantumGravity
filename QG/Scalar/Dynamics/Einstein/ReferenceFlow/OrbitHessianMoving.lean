import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHessianChord

/-! Passing from one exact Hessian test to a moving point and direction. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

/-- The base point moves in the strong phase topology. The variation
need only move in the physical Hilbert space. -/
theorem orbit_hessian_moving {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) {V : ℕ → E → ℝ}
    (hV : ∀ᶠ n in atTop, OrbitTrackingJets r K (V n)) {x : ℕ → Amp} {y : Amp}
    (hx : ∀ᶠ n in atTop, SmoothEnergy (x n) ∧ xNorm 6 (x n) ≤ r/2)
    (hy : SmoothEnergy y) (hY : xNorm 6 y ≤ r/2) (hd : 0 < normAmp y)
    (hP : Tendsto (fun n => newtonPoint (x n)) atTop (𝓝 (newtonPoint y)))
    {a : ℕ → E} {v w : E} (ha : Tendsto (fun n => weakHilbert (a n)) atTop (𝓝 (weakHilbert v)))
    (h : Tendsto (fun n => weakHilbert (v + fderiv ℝ (newtonGradient (V n)) (newtonPoint y) v))
      atTop (𝓝 (weakHilbert w))) :
    Tendsto (fun n => weakHilbert
      (a n + fderiv ℝ (newtonGradient (V n)) (newtonPoint (x n)) (a n)))
      atTop (𝓝 (weakHilbert w)) := by
  let p n := newtonPoint (x n)
  let q := newtonPoint y
  let A n := fderiv ℝ (newtonGradient (V n))
  obtain ⟨B,_,chord⟩ := orbit_hessian_chord hr hK hd
  have hBase : Tendsto (fun n => weakNorm (p n - q)) atTop (𝓝 0) := by
    simpa only [weakNorm,map_sub,Function.comp_apply] using
      tendsto_iff_norm_sub_tendsto_zero.mp ((weakHilbert.continuous.tendsto _).comp hP)
  have hStep : Tendsto (fun n => weakNorm (A n (p n) v - A n q v)) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => weakNorm_nonneg _)
      (g := fun n => B * ‖p n - q‖ * weakNorm v) ?_ ?_
    · filter_upwards [hV,hx,hBase.eventually_le_const (half_pos hd)] with n jets hn close
      apply (chord jets hn.1 hy hn.2 hY _ le_rfl).1
      rwa [← newton_point_distance (hn.1 2) (hy 2)]
    · simpa only [mul_zero,zero_mul] using
        ((tendsto_iff_norm_sub_tendsto_zero.mp hP).const_mul B).mul_const (weakNorm v)
  have hVar : Tendsto (fun n => weakNorm (A n (p n) (a n - v))) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => weakNorm_nonneg _)
      (g := fun n => K * r * weakNorm (a n - v)) ?_ ?_
    · filter_upwards [hV,hx] with n jets hn
      have hs := hn.2.trans (half_le_self hr.le)
      exact ((jets.estimates hn.1 hs).2.1 _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hK) (weakNorm_nonneg _))
    · simpa only [weakNorm,map_sub,mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp ha).const_mul (K*r)
  have hMove := tendsto_zero_iff_norm_tendsto_zero.mpr
    (show Tendsto (fun n => ‖weakHilbert (A n (p n) v - A n q v)‖) atTop (𝓝 0) from hStep)
  have hDir := tendsto_zero_iff_norm_tendsto_zero.mpr
    (show Tendsto (fun n => ‖weakHilbert (A n (p n) (a n - v))‖) atTop (𝓝 0) from hVar)
  have hAll := ((h.add (ha.sub_const (weakHilbert v))).add hMove).add hDir
  rw [sub_self,add_zero,add_zero,add_zero] at hAll
  refine hAll.congr fun n => ?_
  change weakHilbert (v + A n q v) + (weakHilbert (a n) - weakHilbert v) +
    weakHilbert (A n (p n) v - A n q v) + weakHilbert (A n (p n) (a n - v)) =
      weakHilbert (a n + A n (p n) (a n))
  simp only [map_add,map_sub]
  abel

end QG.Scalar.Dynamics.Einstein
