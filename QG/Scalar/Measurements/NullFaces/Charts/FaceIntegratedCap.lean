import QG.Scalar.Measurements.NullFaces.Charts.FacePuncturedStokes

/-! Uniform bounds for the original ADM closing term on a compact slab. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Interval Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel
open QG.Geometry (UnitSphere surfaceFlux normalComponent)

/-- A single compact time slab bounds the normal of the actual signed
integrated spatial current. The graph dates need only lie in the slab
on the shrinking spheres. -/
theorem faceWard_integratedCap_tendsto (j : Index → Function4) {lo hi a R : ℝ}
    (hR : 0 < R) (ha : a ∈ Icc lo hi)
    (hj : ∀ i, ContinuousOn (j i) (Icc lo hi ×ˢ closedBall (0 : Space3) R))
    (f : Function3)
    (hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere, f (δ • n.val) ∈ Icc lo hi) :
    Tendsto (fun δ => (∫ y in ball (0 : Space3) δ, j 0 (a,y)) -
      surfaceFlux (fun i y => ∫ t in a..f y, j i.succ (t,y)) δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := Icc lo hi ×ˢ closedBall (0 : Space3) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hB (i : Index) : ∃ B : ℝ, ∀ p ∈ K, ‖j i p‖ ≤ B := by
    obtain ⟨B,hB⟩ := hK.bddAbove_image (hj i).norm
    exact ⟨B, fun p hp => hB ⟨p,hp,rfl⟩⟩
  choose B hBound using hB
  let C : ℝ := ∑ i, max 0 (B i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => le_max_left _ (B i)
  have hPoint (i : Index) {p : Four} (hp : p ∈ K) : ‖j i p‖ ≤ C :=
    ((hBound i p hp).trans (le_max_right _ _)).trans
      (Finset.single_le_sum (fun i _ => le_max_left _ (B i)) (Finset.mem_univ i))
  have hRadius : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 R := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      (nhdsWithin_le_nhds (Iio_mem_nhds hR) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Iio R)]
      with δ h₀ h₁
    exact ⟨h₀,h₁⟩
  apply faceWard_puncturedCap_tendsto (B := C) (C := 3 * (hi-lo) * C)
  · filter_upwards [hRadius] with δ hδ y hy
    simpa only [Real.norm_eq_abs] using hPoint 0
      (show (a,y) ∈ K from ⟨ha, ball_subset_closedBall (ball_subset_ball hδ.2.le hy)⟩)
  · filter_upwards [hRadius,hf] with δ hδ hfδ n
    have hn : ‖n.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using n.property
    have hx : δ • n.val ∈ closedBall (0 : Space3) R := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.1.le, hn, mul_one]
      exact hδ.2.le
    let b := f (δ • n.val)
    have hb : b ∈ Icc lo hi := hfδ n
    have hLength : |b-a| ≤ hi-lo := (abs_le).2 ⟨by linarith [ha.2,hb.1], by linarith [hb.2,ha.1]⟩
    have hInt (i : Axis) : |∫ t in a..b, j i.succ (t, δ • n.val)| ≤ (hi-lo) * C := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
        (f := fun t => j i.succ (t, δ • n.val)) (fun t ht =>
          hPoint i.succ ⟨(ordConnected_Icc.uIcc_subset ha hb) (uIoc_subset_uIcc ht), hx⟩)
      rw [Real.norm_eq_abs] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hLength hC).trans_eq (mul_comm _ _))
    unfold normalComponent
    calc
      _ ≤ ∑ i : Axis, |n.val i * (∫ t in a..b, j i.succ (t, δ • n.val))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Axis, (hi-lo) * C := by
        apply Finset.sum_le_sum
        intro i _
        have hCoord : |n.val i| ≤ 1 := by
          simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n.val i
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hCoord (abs_nonneg _)).trans (by simpa using hInt i)
      _ = _ := by simp [Finset.sum_const, mul_assoc]

end QG.Scalar.Laboratory
