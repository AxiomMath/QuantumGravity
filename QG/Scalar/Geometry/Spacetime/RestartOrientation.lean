import QG.Scalar.Geometry.Spacetime.NormalIntervalReach

/-! A local isometry near a restart contact is oriented by the image of
one future timelike vector. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

private theorem metricPair_neg_right (g : Tensor) (u w : Four) :
    metricPair g u (-w) = -metricPair g u w := by
  simp only [metricPair,← coordinate_apply,map_neg,mul_neg,Finset.sum_neg_distrib]

private theorem metricPair_neg_both (g : Tensor) (u : Four) : metricPair g (-u) (-u) = metricPair g u u := by
  simp only [metricPair,← coordinate_apply,map_neg,mul_neg,neg_mul,neg_neg]

/-- A future timelike ADM vector pairs strictly negatively with every
positive-time causal vector. -/
theorem adm_metricPair_neg_of_future_timelike {h : Mat3} {N : ℝ} {V : Space3}
    (hh : h.PosDef) (hN : 0 < N) {u v : Four} (hu : 0 ≤ u.1) (hv : 0 < v.1)
    (hU : metricPair (assemble h N (fun j => V j)) u u < 0)
    (hV : metricPair (assemble h N (fun j => V j)) v v ≤ 0) :
    metricPair (assemble h N (fun j => V j)) u v < 0 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp hh.1
  let a := (fun j => u.2 j) + u.1 • (fun j => V j)
  let b := (fun j => v.2 j) + v.1 • (fun j => V j)
  have ha : admSpatialPair h a a < N^2*u.1^2 := by
    rw [adm_metricPair h N _ hs] at hU
    change -(N^2)*u.1*u.1 + admSpatialPair h a a < 0 at hU
    nlinarith only [hU]
  have hb : admSpatialPair h b b ≤ N^2*v.1^2 := by
    rw [adm_metricPair h N _ hs] at hV
    change -(N^2)*v.1*v.1 + admSpatialPair h b b ≤ 0 at hV
    nlinarith only [hV]
  have ha₀ : 0 ≤ admSpatialPair h a a := by
    simpa only [star_trivial,admSpatialPair] using hh.posSemidef.dotProduct_mulVec_nonneg a
  have hCS : admSpatialPair h a b ^ 2 ≤ admSpatialPair h a a * admSpatialPair h b b := by
    simpa only [star_trivial,pow_two,admSpatialPair] using hh.star_dotProduct_mulVec_mul_le a b
  have hAbs : |admSpatialPair h a b| < N^2*u.1*v.1 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ admSpatialPair h a a * admSpatialPair h b b := hCS
      _ ≤ admSpatialPair h a a * (N^2*v.1^2) := mul_le_mul_of_nonneg_left hb ha₀
      _ < (N^2*u.1^2) * (N^2*v.1^2) := mul_lt_mul_of_pos_right ha (by positivity)
      _ = _ := by ring
  rw [adm_metricPair h N _ hs]
  change -(N^2)*u.1*v.1 + admSpatialPair h a b < 0
  linarith only [(le_abs_self _).trans_lt hAbs]

/-- One future timelike image fixes the orientation of an ADM linear
isometry on the entire timelike cone. -/
theorem adm_isometry_preserves_orientation_of_timelike {g k : Tensor}
    (hg : ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧ g = assemble h N (fun j => V j))
    (hk : ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧ k = assemble h N (fun j => V j))
    (L : Four →L[ℝ] Four) (hEq : ∀ u v, metricPair g u v = metricPair k (L u) (L v))
    {u : Four} (huTime : 0 < u.1) (hu : metricPair g u u < 0) (hLu : 0 < (L u).1)
    {w : Four} (hw : metricPair g w w < 0) : 0 < w.1 ↔ 0 < (L w).1 := by
  obtain ⟨h,N,V,hh,hN,rfl⟩ := hg
  obtain ⟨k,P,W,hk,hP,rfl⟩ := hk
  have hU := (hEq u u) ▸ hu
  have hW := (hEq w w) ▸ hw
  constructor
  · intro hwTime
    by_contra! hPast
    have hSrc := adm_metricPair_neg_of_future_timelike hh hN huTime.le hwTime hu hw.le
    have hTarget := adm_metricPair_nonpos_of_future hk (u := L u) (v := -(L w)) hLu.le
      (neg_nonneg.mpr hPast) hU.le (by rw [metricPair_neg_both]; exact hW.le)
    rw [metricPair_neg_right,neg_nonpos,← hEq] at hTarget
    exact hSrc.not_ge hTarget
  · intro hwTime
    by_contra! hPast
    have hTarget := adm_metricPair_neg_of_future_timelike hk hP hLu.le hwTime hU hW.le
    have hSrc := adm_metricPair_nonpos_of_future hh (u := u) (v := -w) huTime.le
      (neg_nonneg.mpr hPast) hu.le (by rw [metricPair_neg_both]; exact hw.le)
    rw [metricPair_neg_right,neg_nonpos,hEq] at hSrc
    exact hTarget.not_ge hSrc

/-- A linear ADM isometry with a future timelike image preserves nonnegative
time components on the entire closed causal cone, in both directions. -/
theorem adm_isometry_preserves_orientation_of_causal {g k : Tensor}
    (hg : ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧ g = assemble h N (fun j => V j))
    (hk : ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧ k = assemble h N (fun j => V j))
    (L : Four →L[ℝ] Four) (hEq : ∀ u v, metricPair g u v = metricPair k (L u) (L v))
    {u : Four} (huTime : 0 < u.1) (hu : metricPair g u u < 0) (hLu : 0 < (L u).1)
    {w : Four} (hw : metricPair g w w ≤ 0) : 0 ≤ w.1 ↔ 0 ≤ (L w).1 := by
  obtain ⟨h,N,V,hh,hN,rfl⟩ := hg
  obtain ⟨k,P,W,hk,hP,rfl⟩ := hk
  have hU := (hEq u u) ▸ hu
  have hW := (hEq w w) ▸ hw
  constructor
  · intro hwTime
    by_contra! hPast
    have hSrc := adm_metricPair_nonpos_of_future hh huTime.le hwTime hu.le hw
    have hTarget := adm_metricPair_neg_of_future_timelike hk hP hLu.le
      (neg_pos.mpr hPast) hU (by rw [metricPair_neg_both]; exact hW)
    rw [metricPair_neg_right,neg_lt_zero] at hTarget
    rw [hEq] at hSrc
    exact hSrc.not_gt hTarget
  · intro hwTime
    by_contra! hPast
    have hTarget := adm_metricPair_nonpos_of_future hk hLu.le hwTime hU.le hW
    have hSrc := adm_metricPair_neg_of_future_timelike hh hN huTime.le
      (neg_pos.mpr hPast) hu (by rw [metricPair_neg_both]; exact hw)
    rw [metricPair_neg_right,neg_lt_zero,hEq] at hSrc
    exact hTarget.not_gt hSrc

/-- On a neighborhood where a differentiable map is isometric, a positive
image of the vertical timelike vector at one contact point fixes its time
orientation after shrinking the neighborhood. -/
theorem eventually_preserves_orientation_of_vertical_isometry {A B : Wait}
    {p : Four} {H : Four → Four} (hH : ContDiffAt ℝ 1 H p)
    (hADM_A : ∀ q : Four, q.1 ∈ A.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ A.metric q = assemble h N (fun j => V j))
    (hADM_B : ∀ q : Four, q.1 ∈ B.times → ∃ (h : Mat3) (N : ℝ) (V : Space3),
      h.PosDef ∧ 0 < N ∧ B.metric q = assemble h N (fun j => V j))
    (hVertical : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hImage : 0 < (fderiv ℝ H p (1,0)).1) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ A.times → (H q).1 ∈ B.times →
      (∀ u v, metricPair (A.metric q) u v =
        metricPair (B.metric (H q)) (fderiv ℝ H q u) (fderiv ℝ H q v)) →
      ∀ w : Four, metricPair (A.metric q) w w ≤ 0 → (0 ≤ w.1 ↔ 0 ≤ (fderiv ℝ H q w).1) := by
  have hCont := ((hH.continuousAt_fderiv one_ne_zero).clm_apply
    (show ContinuousAt (fun _ : Four => ((1,0) : Four)) p from continuousAt_const)).fst
  filter_upwards [hCont.tendsto.eventually (isOpen_Ioi.mem_nhds hImage)] with q hq hA hB hIso w hw
  exact adm_isometry_preserves_orientation_of_causal (hADM_A q hA) (hADM_B (H q) hB)
    (fderiv ℝ H q) hIso zero_lt_one (hVertical q hA) hq hw

end QG.Scalar.Geometry
