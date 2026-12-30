import QG.Scalar.Geometry.Spacetime.HarmonicPatchChart

/-! Exact metric values and scalar first jets in the prescribed harmonic
coordinates on the marked slice. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

@[simp] theorem admSliceJacobian_symm_time {N : ℝ} (hN : 0 < N) (V : Space3)
    (L : Space3 ≃L[ℝ] Space3) :
    (admSliceJacobian N hN V L).symm (1,0) = admUnitNormal N V := by
  apply (admSliceJacobian N hN V L).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, admSliceJacobian_apply]
  simp [admUnitNormal, mul_inv_cancel₀ hN.ne']

@[simp] theorem admSliceJacobian_symm_space {N : ℝ} (hN : 0 < N) (V : Space3)
    (L : Space3 ≃L[ℝ] Space3) (w : Space3) :
    (admSliceJacobian N hN V L).symm (0,w) = (0,L.symm w) := by
  apply (admSliceJacobian N hN V L).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, admSliceJacobian_apply]
  simp

/-- At every marked point covered by an open chart, the chain rule turns
the ADM derivative of the forward map into the exact derivative of its inverse. -/
theorem hasFDerivAt_inverse_ADM_coordinate {C : OpenPartialHomeomorph Four Four}
    {p q : Four} (hp : p ∈ C.source) (hq : C p = q)
    (hInv : DifferentiableAt ℝ C.symm q) {N : ℝ} (hN : 0 < N) (V : Space3)
    (L : Space3 ≃L[ℝ] Space3)
    (hD : HasFDerivAt C (admSliceJacobian N hN V L : Four →L[ℝ] Four) p) :
    HasFDerivAt C.symm ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) q := by
  let J := admSliceJacobian N hN V L
  have he : (C.symm : Four → Four) ∘ C =ᶠ[𝓝 p] id :=
    Filter.mem_of_superset (C.open_source.mem_nhds hp) fun z hz => C.left_inv hz
  have hInv' : HasFDerivAt C.symm (fderiv ℝ C.symm q) (C p) := hq.symm ▸ hInv.hasFDerivAt
  have h := (hInv'.comp p hD).fderiv
  have hh : (fderiv ℝ C.symm q).comp (J : Four →L[ℝ] Four) = ContinuousLinearMap.id ℝ Four :=
    h.symm.trans (he.fderiv_eq.trans fderiv_id)
  have hd : fderiv ℝ C.symm q = (J.symm : Four →L[ℝ] Four) := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hh (J.symm v)
  exact hd ▸ hInv.hasFDerivAt

private theorem metricPair_symm {g : Tensor} (hg : g.IsSymm) (v w : Four) :
    metricPair g v w = metricPair g w v := by
  unfold metricPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg.apply j i]; ring

private theorem metricPair_assemble_space (h : Mat3) (hh : h.IsSymm) (N : ℝ) (V : Space3)
    (u v : Space3) : metricPair (assemble h N (fun j => V j)) (0,u) (0,v) = tensorPair h u v := by
  rw [adm_metricPair _ _ _ hh]
  simp only [zero_smul, add_zero, mul_zero, zero_add, admSpatialPair, dotProduct, mulVec, Finset.mul_sum,
    tensorPair]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The induced metric has unit lapse, zero shift, and the pulled-back
spatial metric at the marked coordinate point. -/
theorem pullMetric_of_ADM_coordinate {Y : Four → Four} {g : Metric4} {p q : Four}
    (hY : Y q = p) {h : Mat3} (hh : h.IsSymm) {N : ℝ} (hN : 0 < N) (V : Space3)
    (L : Space3 ≃L[ℝ] Space3) (hg : g p = assemble h N (fun j => V j))
    (hD : HasFDerivAt Y ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) q) :
    pullMetric Y g q = assemble
      (Matrix.of fun i j => tensorPair h (L.symm (axis i)) (L.symm (axis j))) 1 0 := by
  rw [pullMetric_eq, hY, hg, hD.fderiv]
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · change metricPair (assemble h N (fun j => V j))
      ((admSliceJacobian N hN V L).symm (1,0)) ((admSliceJacobian N hN V L).symm (1,0)) = _
    rw [admSliceJacobian_symm_time, admUnitNormal_unit hh hN]
    simp [assemble]
  · change metricPair (assemble h N (fun j => V j))
      ((admSliceJacobian N hN V L).symm (1,0)) ((admSliceJacobian N hN V L).symm (0,axis b)) = _
    rw [admSliceJacobian_symm_time, admSliceJacobian_symm_space, admUnitNormal_pair hh hN]
    simp [assemble]
  · change metricPair (assemble h N (fun j => V j))
      ((admSliceJacobian N hN V L).symm (0,axis a)) ((admSliceJacobian N hN V L).symm (1,0)) = _
    rw [admSliceJacobian_symm_time, admSliceJacobian_symm_space,
      metricPair_symm (ADM.assemble_symm _ _ _ hh), admUnitNormal_pair hh hN]
    simp [assemble]
  · change metricPair (assemble h N (fun j => V j))
      ((admSliceJacobian N hN V L).symm (0,axis a)) ((admSliceJacobian N hN V L).symm (0,axis b)) = _
    rw [admSliceJacobian_symm_space, admSliceJacobian_symm_space, metricPair_assemble_space h hh]
    rfl

/-- The chart scalar time derivative is the original future-normal derivative,
and its spatial derivative is the pulled-back slice derivative. -/
theorem scalar_fderiv_of_ADM_coordinate {Y : Four → Four} {φ : Function4} {p q : Four}
    (hY : Y q = p) (hφ : DifferentiableAt ℝ φ p)
    {N : ℝ} (hN : 0 < N) (V : Space3) (L : Space3 ≃L[ℝ] Space3)
    (hD : HasFDerivAt Y ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) q) :
    fderiv ℝ (φ ∘ Y) q (1,0) = fderiv ℝ φ p (admUnitNormal N V) ∧
      ∀ w : Space3, fderiv ℝ (φ ∘ Y) q (0,w) = fderiv ℝ φ p (0,L.symm w) := by
  have hφ' : HasFDerivAt φ (fderiv ℝ φ p) (Y q) := hY.symm ▸ hφ.hasFDerivAt
  have hd := (hφ'.comp q hD).fderiv
  rw [hd]
  exact ⟨by simp, fun w => by simp⟩

/-- Matching complete marked data with the same spatial coordinates imply
identical metric values and scalar values and first derivatives in the two
local charts. This theorem applies at each marked point of the overlap. -/
theorem matched_ADM_coordinate_data {A B : Wait} {O O' : Set Space3}
    {σ : SliceIdentification O O'} (hO : IsOpen O) (hMatch : σ.matches A.cauchy B.cauchy)
    {r : Space3} (hr : r ∈ O) {q : Four} {Y Z : Four → Four}
    (hY : Y q = (A.time,r)) (hZ : Z q = (B.time,σ.toFun r))
    {N P : ℝ} (hN : 0 < N) (hP : 0 < P) (V W : Space3)
    (L M : Space3 ≃L[ℝ] Space3)
    (hL : ∀ v, M (fderiv ℝ σ.toFun r v) = L v)
    (hh : (A.cauchy.metric r).IsSymm) (hk : (B.cauchy.metric (σ.toFun r)).IsSymm)
    (hA : A.metric (A.time,r) = assemble (A.cauchy.metric r) N (fun j => V j))
    (hB : B.metric (B.time,σ.toFun r) = assemble (B.cauchy.metric (σ.toFun r)) P (fun j => W j))
    (hF : HasFDerivAt Y ((admSliceJacobian N hN V L).symm : Four →L[ℝ] Four) q)
    (hG : HasFDerivAt Z ((admSliceJacobian P hP W M).symm : Four →L[ℝ] Four) q)
    (ha : DifferentiableAt ℝ A.scalar (A.time,r)) (hb : DifferentiableAt ℝ B.scalar (B.time,σ.toFun r))
    (haVal : ∀ u ∈ O, A.scalar (A.time,u) = A.cauchy.scalar u)
    (hbVal : ∀ u ∈ O', B.scalar (B.time,u) = B.cauchy.scalar u)
    (haN : fderiv ℝ A.scalar (A.time,r) (admUnitNormal N V) = A.cauchy.normalScalar r)
    (hbN : fderiv ℝ B.scalar (B.time,σ.toFun r) (admUnitNormal P W) =
      B.cauchy.normalScalar (σ.toFun r)) :
    pullMetric Y A.metric q = pullMetric Z B.metric q ∧
      (A.scalar ∘ Y) q = (B.scalar ∘ Z) q ∧
      fderiv ℝ (A.scalar ∘ Y) q = fderiv ℝ (B.scalar ∘ Z) q := by
  obtain ⟨hVal, hNormal, hT⟩ := hMatch r hr
  have hσ (v : Space3) : fderiv ℝ σ.toFun r (L.symm v) = M.symm v := by
    apply M.injective
    rw [hL, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hmetr : (Matrix.of fun i j => tensorPair (A.cauchy.metric r) (L.symm (axis i)) (L.symm (axis j))) =
      (Matrix.of fun i j => tensorPair (B.cauchy.metric (σ.toFun r)) (M.symm (axis i)) (M.symm (axis j))) := by
    ext i j
    simpa only [Matrix.of_apply, hσ] using (hT (L.symm (axis i)) (L.symm (axis j))).1
  refine ⟨?_, ?_, ?_⟩
  · rw [pullMetric_of_ADM_coordinate hY hh hN V L hA hF,
      pullMetric_of_ADM_coordinate hZ hk hP W M hB hG, hmetr]
  · simpa only [Function.comp_apply, hY, hZ, haVal r hr, hbVal _ (σ.maps hr)] using hVal
  · obtain ⟨ha₀, haS⟩ := scalar_fderiv_of_ADM_coordinate hY ha hN V L hF
    obtain ⟨hb₀, hbS⟩ := scalar_fderiv_of_ADM_coordinate hZ hb hP W M hG
    have hsameSlice : (fun u => A.scalar (A.time,u)) =ᶠ[𝓝 r]
        (fun u => B.scalar (B.time,σ.toFun u)) := by
      filter_upwards [hO.mem_nhds hr] with u hu
      rw [haVal u hu, hbVal _ (σ.maps hu)]
      exact (hMatch u hu).1
    let J : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
    have hinc (t : ℝ) (s : Space3) : HasFDerivAt (fun q : Space3 => (t,q)) J s :=
      (hasFDerivAt_const t s).prodMk (hasFDerivAt_id s)
    have hσd := (((σ.smooth 1).1 r hr).contDiffAt (hO.mem_nhds hr)).differentiableAt one_ne_zero
    have hsp := ((ha.hasFDerivAt.comp r (hinc A.time r)).fderiv.symm.trans
      (hsameSlice.fderiv_eq.trans
        (hb.hasFDerivAt.comp r ((hinc B.time (σ.toFun r)).comp r hσd.hasFDerivAt)).fderiv))
    have hspace (w : Space3) : fderiv ℝ (A.scalar ∘ Y) q (0,w) =
        fderiv ℝ (B.scalar ∘ Z) q (0,w) := by
      rw [haS, hbS, ← hσ w]
      exact DFunLike.congr_fun hsp (L.symm w)
    have htime : fderiv ℝ (A.scalar ∘ Y) q (1,0) = fderiv ℝ (B.scalar ∘ Z) q (1,0) := by
      rw [ha₀, hb₀, haN, hbN, hNormal]
    apply ContinuousLinearMap.ext
    intro v
    have he : v = v.1 • ((1,0) : Four) + (0,v.2) := by ext <;> simp [smul_eq_mul]
    calc
      _ = fderiv ℝ (A.scalar ∘ Y) q (v.1 • ((1,0) : Four) + (0,v.2)) := congrArg _ he
      _ = fderiv ℝ (B.scalar ∘ Z) q (v.1 • ((1,0) : Four) + (0,v.2)) := by
        simp only [map_add, map_smul, htime, hspace]
      _ = _ := congrArg _ he.symm

end QG.Scalar.Geometry
