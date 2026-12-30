import QG.Scalar.Geometry.Spacetime.HarmonicPullMetricJets

/-! The prescribed normal column gives twice the pulled-back second
fundamental form as the time derivative of the spatial metric. -/

noncomputable section
open Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge
open QG.Geometry (lieMetric entryD axis_sum)

theorem spatial_metricPair (G : Tensor) (u v : Space3) :
    metricPair G (0,u) (0,v) = tensorPair (Matrix.of fun a b : Axis => G a.succ b.succ) u v := by
  simp only [metricPair, tensorPair, Fin.sum_univ_succ, at4, Fin.cases_zero, Fin.cases_succ,
    Matrix.of_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]

private theorem adm_pair_left (h : Mat3) (hs : h.IsSymm) (N : ℝ) (V : Space3)
    (w : Four) (v : Space3) :
    metricPair (assemble h N (fun k => V k)) w (0,v) = tensorPair h (w.2 + w.1 • V) v := by
  rw [adm_metricPair _ _ _ hs]
  simp only [neg_mul, mul_zero, zero_add, zero_smul, add_zero, admSpatialPair, dotProduct,
    Matrix.mulVec, Finset.mul_sum, tensorPair]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change (w.2 i + w.1 * V i) * (h i j * v j) =
      h i j * (w.2 i + w.1 * V i) * v j
    ring

private theorem adm_pair_right (h : Mat3) (hs : h.IsSymm) (N : ℝ) (V : Space3)
    (u : Space3) (w : Four) :
    metricPair (assemble h N (fun k => V k)) (0,u) w = tensorPair h u (w.2 + w.1 • V) := by
  rw [adm_metricPair _ _ _ hs]
  simp only [mul_zero, zero_mul, zero_add, zero_smul, add_zero, admSpatialPair, dotProduct,
    Matrix.mulVec, Finset.mul_sum, tensorPair]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change u i * (h i j * (w.2 j + w.1 * V j)) = h i j * u i * (w.2 j + w.1 * V j)
    ring

private theorem shift_column {r : Space3} {A : Space3 → ℝ} {W : Space3 → Space3}
    {w : Space3 →L[ℝ] Space3} (hA : DifferentiableAt ℝ A r) (hW : HasFDerivAt W w r)
    {G : Space3 → Four} (hG : G =ᶠ[𝓝 r] fun x => A x • ((1,-W x) : Four)) (v : Space3) :
    let D := fderiv ℝ G r v
    D.2 + D.1 • W r = -(A r • w v) := by
  dsimp only
  have hd := (hA.hasFDerivAt.smul ((hasFDerivAt_const (1 : ℝ) r).prodMk hW.neg)).fderiv
  change fderiv ℝ (fun x => A x • ((1,-W x) : Four)) r = _ at hd
  rw [hG.fderiv_eq, hd]
  simp [add_assoc, smul_neg, smul_eq_mul]

private theorem spatial_linear (F : Space3 →L[ℝ] ℝ) (u : Space3) :
    F u = ∑ i : Axis, u i * F (axis i) := by
  conv_lhs => rw [← axis_sum u]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem shift_linear {V : Space3 → Space3} {r : Space3}
    (hV : DifferentiableAt ℝ V r) (u : Space3) (a : Axis) :
    (fderiv ℝ V r u) a = ∑ b : Axis, u b * partialD (fun w => V w a) b r := by
  let J : Space3 →L[ℝ] ℝ := EuclideanSpace.proj a
  have h := (J.hasFDerivAt.comp r hV.hasFDerivAt).fderiv
  change fderiv ℝ (fun w => V w a) r = J.comp (fderiv ℝ V r) at h
  change (J.comp (fderiv ℝ V r)) u = _
  rw [← h, spatial_linear]
  rfl

private theorem adm_spatial_speed {g : Metric4} {t : ℝ} {r : Space3}
    {K : Mat3} {N : ℝ} (hN : 0 < N) {V : Space3 → Space3}
    (hV : DifferentiableAt ℝ V r)
    (hg : ∀ a b, DifferentiableAt ℝ (fun p => g p a b) (t,r))
    (hRate : ∀ a b : Axis, HasDerivAt (fun s => g (s,r) a.succ b.succ)
      (2 * N * K a b + lieMetric (fun w => Matrix.of fun i j => g (t,w) i.succ j.succ)
        (fun k w => V w k) a b r) t)
    (u v : Space3) :
    let h := Matrix.of fun a b : Axis => g (t,r) a.succ b.succ
    let H := Matrix.of fun a b : Axis =>
      fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (admUnitNormal N (V r))
    let DV := fderiv ℝ V r
    tensorPair H u v + tensorPair h (-(N⁻¹ • DV u)) v +
      tensorPair h u (-(N⁻¹ • DV v)) = 2 * tensorPair K u v := by
  intro h H DV
  have htime (a b : Axis) :
      fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (1,0) =
        2 * N * K a b + lieMetric (fun w => Matrix.of fun i j => g (t,w) i.succ j.succ)
          (fun k w => V w k) a b r := by
    have h : HasDerivAt (fun s => g (s,r) a.succ b.succ)
        (fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (1,0)) t := by
      have hi : HasDerivAt (fun s => (s,r)) ((1,0) : Four) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
      exact (hg a.succ b.succ).hasFDerivAt.comp_hasDerivAt t hi
    exact h.unique (hRate a b)
  have hspace (a b k : Axis) :
      fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (0,axis k) =
        entryD (fun w => Matrix.of fun i j => g (t,w) i.succ j.succ) k a b r := by
    let J := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
    have hslice : HasFDerivAt (fun w : Space3 => (t,w)) J r :=
      (hasFDerivAt_const t r).prodMk (hasFDerivAt_id r)
    have hd := DFunLike.congr_fun (((hg a.succ b.succ).hasFDerivAt.comp r hslice).fderiv) (axis k)
    exact hd.symm
  have hH (a b : Axis) : H a b = 2 * K a b + N⁻¹ *
      (∑ k, h k b * partialD (fun w => V w k) a r +
        ∑ k, h a k * partialD (fun w => V w k) b r) := by
    have he : admUnitNormal N (V r) = N⁻¹ • ((1,0) - (0,V r) : Four) := by
      ext <;> simp [admUnitNormal, smul_eq_mul]
    have hv := linear_expansion (fderiv ℝ (fun p => g p a.succ b.succ) (t,r)) (0,V r)
    rw [Fin.sum_univ_succ] at hv
    change _ = 0 • fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (1,0) +
      ∑ k : Axis, V r k • fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (0,axis k) at hv
    change fderiv ℝ (fun p => g p a.succ b.succ) (t,r) (admUnitNormal N (V r)) = _
    rw [he, map_smul, map_sub, htime, hv]
    simp only [smul_eq_mul, hspace, lieMetric, Finset.sum_add_distrib, h, Matrix.of_apply]
    field_simp [hN.ne']
    ring
  have hL : tensorPair h (-(N⁻¹ • DV u)) v =
      -(∑ a : Axis, ∑ b : Axis,
        (N⁻¹ * ∑ k, h k b * partialD (fun w => V w k) a r) * u a * v b) := by
    simp only [tensorPair, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, shift_linear hV, DV, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun k b : Axis => h k b * -(N⁻¹ *
      ∑ a, u a * partialD (fun w => V w k) a r) * v b)]
    rw [Finset.sum_comm (f := fun a b : Axis => -((N⁻¹ *
      ∑ k, h k b * partialD (fun w => V w k) a r) * u a * v b))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg, neg_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  have hR : tensorPair h u (-(N⁻¹ • DV v)) =
      -(∑ a : Axis, ∑ b : Axis,
        (N⁻¹ * ∑ k, h a k * partialD (fun w => V w k) b r) * u a * v b) := by
    simp only [tensorPair, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, shift_linear hV, DV, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hL, hR]
  simp only [tensorPair, hH, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

/-- The time jet depends only on the ADM curvature and the inverse chart's
spatial derivative. The normal-column prescription holds on a slice germ. -/
theorem pullMetric_spatial_time_jet_of_ADM {Y : Four → Four} {g : Metric4}
    {t : ℝ} {r : Space3} {P : Space3 → Space3} {N : Space3 → ℝ} {V : Space3 → Space3}
    {K : Mat3} (hY : ContDiffAt ℝ 2 Y (0,r)) (hP : DifferentiableAt ℝ P r)
    (hSlice : (fun w : Space3 => Y (0,w)) =ᶠ[𝓝 r] fun w => (t,P w))
    (hNorm : (fun w : Space3 => fderiv ℝ Y (0,w) (1,0)) =ᶠ[𝓝 r]
      fun w => admUnitNormal (N (P w)) (V (P w)))
    (hN : 0 < N (P r)) (hND : DifferentiableAt ℝ N (P r))
    (hV : DifferentiableAt ℝ V (P r))
    (hg : ∀ a b, DifferentiableAt ℝ (fun p => g p a b) (t,P r))
    (hSymm : (Matrix.of fun a b : Axis => g (t,P r) a.succ b.succ).IsSymm)
    (hMetric : g (t,P r) = assemble (Matrix.of fun a b : Axis => g (t,P r) a.succ b.succ)
      (N (P r)) (fun a => V (P r) a))
    (hRate : ∀ a b : Axis, HasDerivAt (fun s => g (s,P r) a.succ b.succ)
      (2 * N (P r) * K a b + lieMetric (fun w => Matrix.of fun i j => g (t,w) i.succ j.succ)
        (fun k w => V w k) a b (P r)) t)
    (i j : Axis) :
    HasDerivAt (fun s => pullMetric Y g (s,r) i.succ j.succ)
      (2 * tensorPair K (fderiv ℝ P r (axis i)) (fderiv ℝ P r (axis j))) 0 := by
  let q : Four := (0,r)
  let p : Four := (t,P r)
  let A : Space3 → ℝ := fun w => (N (P w))⁻¹
  let W : Space3 → Space3 := V ∘ P
  let DP := fderiv ℝ P r
  let DV := fderiv ℝ V (P r)
  have hY' := hY.differentiableAt (by norm_num)
  have hyq : Y q = p := hSlice.eq_of_nhds
  have hd (i : Axis) : fderiv ℝ Y q (0,axis i) = (0,DP (axis i)) := by
    have hinc : HasFDerivAt (fun w : Space3 => (0,w))
        ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) r :=
      (hasFDerivAt_const (0 : ℝ) r).prodMk (hasFDerivAt_id r)
    have he := (hY'.hasFDerivAt.comp r hinc).fderiv.symm.trans
      (hSlice.fderiv_eq.trans ((hasFDerivAt_const t r).prodMk hP.hasFDerivAt).fderiv)
    exact DFunLike.congr_fun he (axis i)
  have hnormal : fderiv ℝ Y q (1,0) = admUnitNormal (N (P r)) (V (P r)) := hNorm.eq_of_nhds
  have hA : DifferentiableAt ℝ A r :=
    (differentiableAt_inv hN.ne').comp r (hND.comp r hP)
  have hW : HasFDerivAt W (DV.comp DP) r :=
    hV.hasFDerivAt.comp r hP.hasFDerivAt
  have hForm : (fun w : Space3 => fderiv ℝ Y (0,w) (1,0)) =ᶠ[𝓝 r]
      fun w => A w • ((1,-W w) : Four) :=
    hNorm.mono fun w hw => hw.trans (by
      change admUnitNormal (N (P w)) (V (P w)) = _
      ext <;> simp [admUnitNormal, A, W, smul_eq_mul])
  have hShift (k : Axis) := shift_column hA hW hForm (axis k)
  simp only [A, W, Function.comp_apply, ContinuousLinearMap.comp_apply] at hShift
  have hDifferentiable (a b : Index) : DifferentiableAt ℝ (fun p => g p a b) (Y (0,r)) := by
    rw [show Y (0,r) = (t,P r) from hyq]
    exact hg a b
  have hJ := pullMetric_spatial_time_jet hY hDifferentiable i j
  simp only at hJ
  rw [show Y (0,r) = p from hyq, show fderiv ℝ Y (0,r) (1,0) = _ from hnormal,
    show fderiv ℝ Y (0,r) (0,axis i) = _ from hd i,
    show fderiv ℝ Y (0,r) (0,axis j) = _ from hd j,
    spatial_metricPair, hMetric, adm_pair_left _ hSymm, adm_pair_right _ hSymm] at hJ
  rw [hShift i, hShift j] at hJ
  simp only [Matrix.of_apply] at hJ
  rw [adm_spatial_speed hN hV hg hRate (DP (axis i)) (DP (axis j))] at hJ
  exact hJ

end QG.Scalar.Geometry
