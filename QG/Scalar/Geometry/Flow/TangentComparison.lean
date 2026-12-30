import QG.Scalar.Geometry.Flow.Duhamel

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Geometry.EinsteinFlow.TangentWindow
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {c : Constants} {F : EinsteinFlow c} {d K δ T t : ℝ} {x : Amp}

/-- The difference of the two tangent propagators is the propagated integral
of the difference of their linearized Hamiltonian velocities. -/
theorem comparison (W : F.TangentWindow d K) (hδ : δ ∈ Ioc 0 d)
    (hx : SmoothEnergy x) (hb : xNorm 6 x ≤ δ) (hT : 4 * T < F.time / δ)
    (hg : ∀ s, |s| ≤ T → xNorm 6 (F.flow x s) ≤ δ) (ht : |t| < T)
    {z w : Amp} (hz : SmoothEnergy z) (hzδ : xNorm 6 z ≤ δ) (hw : SmoothEnergy w) (m : ℕ) :
    let v := F.tangent z w
    let g := fun s => vectorField (F.gradient.linearization (F.flow x s) (v s)) -
      vectorField (F.gradient.linearization (F.flow z s) (v s))
    coordinates m (F.tangent x w t) = coordinates m (v t) +
      ∫ s in (0 : ℝ)..t, coordinates m (F.tangent (F.flow x s) (g s) (t - s)) := by
  let v := F.tangent z w
  let V (y : Amp) (s : ℝ) := vectorField (F.gradient.linearization (F.flow y s) (v s))
  let g (s : ℝ) := V x s - V z s
  let b (s : ℝ) := V z s - V x s
  let J := Ioo (-T) T
  have hT₀ : 0 < T := (abs_nonneg _).trans_lt ht
  have hT₁ : T < F.time / δ := by linarith
  have hdate (s : ℝ) (hs : |s| < T) := hs.trans hT₁
  have IX := W.interval hδ hx hb
  have IZ := W.interval hδ hz hzδ
  have hv (s : ℝ) (hs : |s| < T) : SmoothEnergy (v s) := (IZ.equation w hw s (hdate s hs).le).1
  have hV (y : Amp) (I : F.TangentInterval K y (F.time / δ)) (s : ℝ) (hs : |s| < T) :
      SmoothEnergy (V y s) := by
    obtain ⟨hball, hS, _⟩ := I.solved.2 s (abs_le.mp (hdate s hs).le)
    have hL := F.gradient.linearization_smoothEnergy
      ⟨hball.1, hball.2.trans_le F.subset⟩ hS (hv s hs)
    exact fun j => (vectorField_bound_of_spatial j (fun i => (spatialAxis_bound j i (hL (j + 1))).1)).1
  have hVC (y : Amp) (I : F.TangentInterval K y (F.time / δ)) (j : ℕ) :
      ContinuousOn (coordinates j ∘ V y) J := by
    have hy (s : ℝ) (hs : s ∈ J) : inBall F.gradient.radius (F.flow y s) ∧ SmoothEnergy (F.flow y s) := by
      obtain ⟨hball, hS, _⟩ := I.solved.2 s (abs_le.mp (hdate s (abs_lt.mpr hs)).le)
      exact ⟨⟨hball.1, hball.2.trans_le F.subset⟩, hS⟩
    have hyC (i : ℕ) : ContDiffOn ℝ 0 (coordinates i ∘ F.flow y) J :=
      contDiffOn_zero.mpr fun s hs => (solves_coordinates_hasDerivAt I.solved i s
        (abs_le.mp (hdate s (abs_lt.mpr hs)).le)).continuousAt.continuousWithinAt
    have hvC (i : ℕ) : ContDiffOn ℝ 0 (coordinates i ∘ v) J :=
      contDiffOn_zero.mpr fun s hs =>
        ((IZ.equation w hw s (hdate s (abs_lt.mpr hs)).le).2 i).continuousAt.continuousWithinAt
    exact (F.gradient.contDiffOn_linearized_velocity hy
      (fun s hs => hv s (abs_lt.mpr hs)) hyC hvC j).continuousOn
  have hbS (s : ℝ) (hs : |s| < T) : SmoothEnergy (b s) :=
    fun j => x_sub (hV z IZ s hs j) (hV x IX s hs j)
  have hgS (s : ℝ) (hs : |s| < T) : SmoothEnergy (g s) :=
    fun j => x_sub (hV x IX s hs j) (hV z IZ s hs j)
  have hbC (j : ℕ) : ContinuousOn (coordinates j ∘ b) J :=
    ((hVC z IZ j).sub (hVC x IX j)).congr fun s hs =>
      coordinates_sub (hV z IZ s (abs_lt.mpr hs) j) (hV x IX s (abs_lt.mpr hs) j)
  have hvD (s : ℝ) (hs : |s| < T) (j : ℕ) : HasDerivAt (coordinates j ∘ v)
      (coordinates j (V x s) + coordinates j (b s)) s := by
    change HasDerivAt (coordinates j ∘ v)
      (coordinates j (V x s) + coordinates j (V z s - V x s)) s
    rw [coordinates_sub (hV z IZ s hs j) (hV x IX s hs j), ← add_sub_assoc, add_sub_cancel_left]
    exact (IZ.equation w hw s (hdate s hs).le).2 j
  have h0 : |(0 : ℝ)| < T := by simpa only [abs_zero] using hT₀
  have hi := W.duhamel hδ hx hb hT hg ht hv hbS hbC hvD m
  have hinit : coordinates m (F.tangent x (v 0) t) = coordinates m (F.tangent x w t) := by
    have hvs := (IX.equation (v 0) (hv 0 h0) t (hdate t ht).le).1
    have hws := (IX.equation w hw t (hdate t ht).le).1
    exact SmallBranch.coordinates_congr (hvs m) (hws m)
      (IX.input_congr (hdate t ht).le (hv 0 h0) hw (IZ.initial w hw))
  have hneg : (∫ s in (0 : ℝ)..t, coordinates m (F.tangent (F.flow x s) (b s) (t - s))) =
      -(∫ s in (0 : ℝ)..t, coordinates m (F.tangent (F.flow x s) (g s) (t - s))) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    have hsabs : |s| ≤ |t| ∧ |t - s| ≤ |t| := by
      rcases le_total 0 t with hnon | hneg
      · rw [uIcc_of_le hnon] at hs
        rw [abs_of_nonneg hs.1, abs_of_nonneg hnon, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact ⟨hs.2, by linarith [hs.1]⟩
      · rw [uIcc_of_ge hneg] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos hneg, abs_of_nonpos (sub_nonpos.mpr hs.1)]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsT := hsabs.1.trans_lt ht
    have hst := (hsabs.2.trans_lt ht).trans hT₁
    have hflow := (IX.solved.2 s (abs_le.mp (hdate s hsT).le)).2.1
    have IR := W.interval hδ hflow (hg s hsT.le)
    have he : b s = (-1 : ℝ) • g s := by simp only [b, g, neg_one_smul, neg_sub]
    have heq : F.tangent (F.flow x s) (b s) (t - s) =ᵐ[volume]
        (-1 : ℝ) • F.tangent (F.flow x s) (g s) (t - s) := by
      rw [he]
      exact IR.apply_smul hst.le (hgS s hsT) _
    have hg' := (IR.equation (g s) (hgS s hsT) (t - s) hst.le).1 m
    have hb' := (IR.equation (b s) (hbS s hsT) (t - s) hst.le).1 m
    change coordinates m (F.tangent (F.flow x s) (b s) (t - s)) =
      -coordinates m (F.tangent (F.flow x s) (g s) (t - s))
    rw [SmallBranch.coordinates_congr hb' (x_smul _ hg') heq, coordinates_smul _ hg', neg_one_smul]
  rw [hinit, hneg] at hi
  change coordinates m (F.tangent x w t) = coordinates m (v t) +
    ∫ s in (0 : ℝ)..t, coordinates m (F.tangent (F.flow x s) (g s) (t - s))
  exact eq_add_of_sub_eq (by simpa only [sub_eq_add_neg] using hi.symm)

end QG.Scalar.Geometry.EinsteinFlow.TangentWindow
