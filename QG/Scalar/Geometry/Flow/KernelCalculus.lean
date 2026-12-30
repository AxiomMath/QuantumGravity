import QG.Scalar.Geometry.Flow.TangentComparison
import QG.Scalar.Geometry.Flow.HessianRate

/-! Endpoint calculus and comparison for the two-date tangent propagator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T s t : ℝ} {x z w : Amp}

theorem sub_date_lt (hT : 4 * T < F.time / δ) (hs : |s| ≤ T) (ht : |t| ≤ T) :
    |t - s| < F.time / δ := by
  apply (abs_sub _ _).trans_lt
  linarith [abs_nonneg s]

theorem kernel_smooth (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hsize : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hg : ∀ u, |u| ≤ T → xNorm 6 (F.flow x u) ≤ δ)
    (hs : |s| ≤ T) (ht : |t| ≤ T) (hw : SmoothEnergy w) :
    SmoothEnergy (F.tangent (F.flow x s) w (t - s)) :=
  ((W.at_date hδ hx hsize hT hg hs).equation w hw (t - s) (sub_date_lt hT hs ht).le).1

theorem kernel_velocity_smooth (G : PhaseGradient F.base) {y v : Amp}
    (hy : inBall G.radius y) (hyS : SmoothEnergy y) (hv : SmoothEnergy v) :
    SmoothEnergy (vectorField (G.linearization y v)) := by
  have hL := G.linearization_smoothEnergy hy hyS hv
  exact fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hL (m + 1))).1)).1

/-- The target derivative of the two-date propagator is the homogeneous
linearized velocity at the actual reached state. -/
theorem kernel_target_derivative (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hsize : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hg : ∀ u, |u| ≤ T → xNorm 6 (F.flow x u) ≤ δ)
    (hs : |s| ≤ T) (ht : |t| ≤ T) (hw : SmoothEnergy w) (m : ℕ) :
    HasDerivAt (fun u => coordinates m (F.tangent (F.flow x s) w (u - s)))
      (coordinates m (vectorField (F.gradient.linearization (F.flow x t)
        (F.tangent (F.flow x s) w (t - s))))) t := by
  have hX := W.interval hδ hx hsize
  have hS := W.at_date hδ hx hsize hT hg hs
  have hst := (sub_date_lt hT hs ht).le
  have hs' : |s| ≤ F.time / δ := by linarith [abs_nonneg s]
  have ht' : |t| ≤ F.time / δ := by linarith [abs_nonneg s]
  have he : s + (t - s) = t := by ring
  have ha := F.solves_autonomy hX.solved hS.solved hs' hS.solved.1.symm
    (b := t - s) (by rwa [he]) hst
  rw [he] at ha
  have hEq := SmallBranch.coordinates_congr (hX.solved.2 t (abs_le.mp ht')).1.1
    (hS.solved.2 (t - s) (abs_le.mp hst)).1.1 ha
  have hd := ((hS.equation w hw (t - s) hst).2 m).scomp t ((hasDerivAt_id' t).sub_const s)
  simp only [one_smul] at hd
  have heq : F.gradient.linearization (F.flow x t) (F.tangent (F.flow x s) w (t - s)) =
      F.gradient.linearization (F.flow (F.flow x s) (t - s)) (F.tangent (F.flow x s) w (t - s)) := by
    unfold PhaseGradient.linearization
    rw [hEq]
  rw [heq]
  exact hd

/-- The source derivative propagates the negative homogeneous velocity
of the fixed direction at the source. -/
theorem kernel_source_derivative (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hsize : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hg : ∀ u, |u| ≤ T → xNorm 6 (F.flow x u) ≤ δ)
    (hs : |s| < T) (ht : |t| < T) (hw : SmoothEnergy w) (m : ℕ) :
    HasDerivAt (fun u => coordinates m (F.tangent (F.flow x u) w (t - u)))
      (coordinates m (F.tangent (F.flow x s)
        ((-1 : ℝ) • vectorField (F.gradient.linearization (F.flow x s) w)) (t - s))) s := by
  let b (r : ℝ) := (-1 : ℝ) • vectorField (F.gradient.linearization (F.flow x r) w)
  have hbase (r : ℝ) (hr : |r| < T) := (W.interval hδ hx hsize).solved.2 r
    (abs_le.mp (hr.le.trans (show T ≤ F.time / δ by linarith [abs_nonneg r])))
  have hb (r : ℝ) (hr : |r| < T) : SmoothEnergy (b r) := by
    have h := hbase r hr
    exact fun j => x_smul _ (kernel_velocity_smooth F.gradient
      ⟨h.1.1, h.1.2.trans_le F.subset⟩ h.2.1 hw j)
  refine W.departure_derivative (v := fun _ => w) (b := b) hδ hx hsize hT hg ht
    (fun _ _ => hw) ?_ hs (hb s hs) m
  intro r hr j
  have h := hbase r hr
  have hj := kernel_velocity_smooth F.gradient ⟨h.1.1, h.1.2.trans_le F.subset⟩ h.2.1 hw j
  change HasDerivAt (fun _ : ℝ => coordinates j w)
    (coordinates j (vectorField (F.gradient.linearization (F.flow x r) w)) +
      coordinates j ((-1 : ℝ) • vectorField (F.gradient.linearization (F.flow x r) w))) r
  rw [coordinates_smul _ hj, neg_one_smul, add_neg_cancel]
  exact hasDerivAt_const r _

/-- Comparison of two tangent propagators with the same absolute endpoints.
The forcing is integrated along the segment joining those endpoints on the
original slab. -/
theorem kernel_comparison (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hxδ : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hgX : ∀ u, |u| ≤ T → xNorm 6 (F.flow x u) ≤ δ)
    (hs : |s| < T) (ht : |t| < T) (hz : SmoothEnergy z) (hzδ : xNorm 6 z ≤ δ)
    (hgZ : ∀ u, |u| ≤ T → xNorm 6 (F.flow z u) ≤ δ) (hw : SmoothEnergy w) (m : ℕ) :
    let v := fun r => F.tangent (F.flow z s) w (r - s)
    let g := fun r => vectorField (F.gradient.linearization (F.flow x r) (v r)) -
      vectorField (F.gradient.linearization (F.flow z r) (v r))
    coordinates m (F.tangent (F.flow x s) w (t - s)) =
      coordinates m (v t) + ∫ r in s..t, coordinates m (F.tangent (F.flow x r) (g r) (t - r)) := by
  let v (r : ℝ) := F.tangent (F.flow z s) w (r - s)
  let V (y : Amp) (r : ℝ) := vectorField (F.gradient.linearization (F.flow y r) (v r))
  let g (r : ℝ) := V x r - V z r
  let b (r : ℝ) := V z r - V x r
  let J := Ioo (-T) T
  have hT₁ : T < F.time / δ := by linarith [abs_nonneg s]
  have hX := W.interval hδ hx hxδ
  have hZ := W.interval hδ hz hzδ
  have hsrc := W.at_date hδ hz hzδ hT hgZ hs.le
  have hv (r : ℝ) (hr : |r| < T) : SmoothEnergy (v r) :=
    W.kernel_smooth hδ hz hzδ hT hgZ hs.le hr.le hw
  have hvD (r : ℝ) (hr : |r| < T) (j : ℕ) :
      HasDerivAt (coordinates j ∘ v) (coordinates j (V z r)) r :=
    W.kernel_target_derivative hδ hz hzδ hT hgZ hs.le hr.le hw j
  have hV (y : Amp) (H : F.TangentInterval K y (F.time / δ)) (r : ℝ) (hr : |r| < T) :
      SmoothEnergy (V y r) := by
    obtain ⟨hy, hyS, _⟩ := H.solved.2 r (abs_le.mp (hr.trans hT₁).le)
    exact kernel_velocity_smooth F.gradient ⟨hy.1, hy.2.trans_le F.subset⟩ hyS (hv r hr)
  have hVC (y : Amp) (H : F.TangentInterval K y (F.time / δ)) (j : ℕ) :
      ContinuousOn (coordinates j ∘ V y) J := by
    have hy (r : ℝ) (hr : r ∈ J) : inBall F.gradient.radius (F.flow y r) ∧ SmoothEnergy (F.flow y r) := by
      obtain ⟨hball, hS, _⟩ := H.solved.2 r (abs_le.mp ((abs_lt.mpr hr).trans hT₁).le)
      exact ⟨⟨hball.1, hball.2.trans_le F.subset⟩, hS⟩
    have hyC (i : ℕ) : ContDiffOn ℝ 0 (coordinates i ∘ F.flow y) J :=
      contDiffOn_zero.mpr fun r hr => (solves_coordinates_hasDerivAt H.solved i r
        (abs_le.mp ((abs_lt.mpr hr).trans hT₁).le)).continuousAt.continuousWithinAt
    have hvC (i : ℕ) : ContDiffOn ℝ 0 (coordinates i ∘ v) J :=
      contDiffOn_zero.mpr fun r hr => (hvD r (abs_lt.mpr hr) i).continuousAt.continuousWithinAt
    exact (F.gradient.contDiffOn_linearized_velocity hy
      (fun r hr => hv r (abs_lt.mpr hr)) hyC hvC j).continuousOn
  have hsub : uIcc s t ⊆ J := ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht)
  have hb (r : ℝ) (hr : |r| < T) : SmoothEnergy (b r) :=
    fun j => x_sub (hV z hZ r hr j) (hV x hX r hr j)
  have hg (r : ℝ) (hr : |r| < T) : SmoothEnergy (g r) :=
    fun j => x_sub (hV x hX r hr j) (hV z hZ r hr j)
  have hbC (j : ℕ) : ContinuousOn (coordinates j ∘ b) J :=
    ((hVC z hZ j).sub (hVC x hX j)).congr fun r hr =>
      coordinates_sub (hV z hZ r (abs_lt.mpr hr) j) (hV x hX r (abs_lt.mpr hr) j)
  have hder (r : ℝ) (hr : |r| < T) (j : ℕ) : HasDerivAt (coordinates j ∘ v)
      (coordinates j (V x r) + coordinates j (b r)) r := by
    change HasDerivAt (coordinates j ∘ v)
      (coordinates j (V x r) + coordinates j (V z r - V x r)) r
    rw [coordinates_sub (hV z hZ r hr j) (hV x hX r hr j), ← add_sub_assoc, add_sub_cancel_left]
    exact hvD r hr j
  have hcont : ContinuousOn (fun r => coordinates m (F.tangent (F.flow x r) (b r) (t - r))) (uIcc s t) := by
    refine W.continuous (x := F.flow x) (v := b) (t := fun r => t - r) hδ isCompact_uIcc
      ?_ ?_ (fun j => (hbC j).mono hsub) (continuous_const.sub continuous_id).continuousOn m
    · intro r hr
      have hr' := abs_lt.mpr (hsub hr)
      exact ⟨(hX.solved.2 r (abs_le.mp (hr'.trans hT₁).le)).2.1,
        hb r hr', hgX r hr'.le, (sub_date_lt hT hr'.le ht.le).le⟩
    · exact fun j r hr => (solves_coordinates_hasDerivAt hX.solved j r
        (abs_le.mp ((abs_lt.mpr (hsub hr)).trans hT₁).le)).continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => W.departure_derivative hδ hx hxδ hT hgX ht hv hder
      (abs_lt.mpr (hsub hr)) (hb r (abs_lt.mpr (hsub hr))) m) hcont.intervalIntegrable
  have hzero : |(0 : ℝ)| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hTgt := W.at_date hδ hx hxδ hT hgX ht.le
  have hSrc := W.at_date hδ hx hxδ hT hgX hs.le
  have eT := SmallBranch.coordinates_congr ((hTgt.equation _ (hv t ht) 0 hzero).1 m)
    (hv t ht m) (hTgt.initial _ (hv t ht))
  have ev : v s =ᵐ[volume] w := by
    simpa only [v, sub_self] using hsrc.initial w hw
  have hst := (sub_date_lt hT hs.le ht.le).le
  have eS := SmallBranch.coordinates_congr ((hSrc.equation _ (hv s hs) (t - s) hst).1 m)
    ((hSrc.equation _ hw (t - s) hst).1 m) (hSrc.input_congr hst (hv s hs) hw ev)
  have hneg : (∫ r in s..t, coordinates m (F.tangent (F.flow x r) (b r) (t - r))) =
      -(∫ r in s..t, coordinates m (F.tangent (F.flow x r) (g r) (t - r))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' := abs_lt.mpr (hsub hr)
    have hrt := (sub_date_lt hT hr'.le ht.le).le
    have H := W.at_date hδ hx hxδ hT hgX hr'.le
    have he : b r = (-1 : ℝ) • g r := by simp only [b, g, neg_one_smul, neg_sub]
    have hAE : F.tangent (F.flow x r) (b r) (t - r) =ᵐ[volume]
        (-1 : ℝ) • F.tangent (F.flow x r) (g r) (t - r) := by
      rw [he]
      exact H.apply_smul hrt (hg r hr') _
    have hG := (H.equation _ (hg r hr') (t - r) hrt).1 m
    have hB := (H.equation _ (hb r hr') (t - r) hrt).1 m
    change coordinates m (F.tangent (F.flow x r) (b r) (t - r)) =
      -coordinates m (F.tangent (F.flow x r) (g r) (t - r))
    rw [SmallBranch.coordinates_congr hB (x_smul _ hG) hAE, coordinates_smul _ hG, neg_one_smul]
  simp only [sub_self] at hi
  rw [eT, eS, hneg] at hi
  change coordinates m (F.tangent (F.flow x s) w (t - s)) =
    coordinates m (v t) + ∫ r in s..t, coordinates m (F.tangent (F.flow x r) (g r) (t - r))
  calc
    _ = coordinates m (v t) -
        (coordinates m (v t) - coordinates m (F.tangent (F.flow x s) w (t - s))) := by abel
    _ = _ := by rw [← hi, sub_neg_eq_add]

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
