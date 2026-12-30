import QG.Scalar.Geometry.Spacetime.BoundaryFieldJets
import QG.Scalar.Geometry.Spacetime.NormalGeodesic

/-! First jets transfer through the common chart used to flatten a restart
section and determine the complete coordinate Cauchy data there. -/

noncomputable section
open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

theorem pullMetric_first_jet_congr {g k : Metric4} {R : Four → Four} {p : Four}
    (hR : ContDiffAt ℝ 2 R p) (hg : DifferentiableAt ℝ g (R p))
    (hk : DifferentiableAt ℝ k (R p)) (hValue : g (R p) = k (R p))
    (hDeriv : fderiv ℝ g (R p) = fderiv ℝ k (R p)) :
    pullMetric R g p = pullMetric R k p ∧
      fderiv ℝ (pullMetric R g) p = fderiv ℝ (pullMetric R k) p := by
  have hR' := (hR.differentiableAt (by norm_num)).hasFDerivAt
  let J := jacobian R
  let JT := fun q => (J q)ᵀ
  have hJ : DifferentiableAt ℝ J p := by
    apply ContDiffAt.differentiableAt _ (show (1 : ℕ∞ω) ≠ 0 by norm_num)
    apply ADM.contDiffAt_metric_iff.mpr
    intro a b
    have h := hR.fderiv_right (m := 1) (by norm_num)
    simpa only [J,jacobian,matrixOf_apply,← coordinate_apply,Function.comp_def] using
      (coordinate a).contDiff.contDiffAt.comp p (h.clm_apply (contDiffAt_const (c := unit4 b)))
  have hJT : DifferentiableAt ℝ JT p := by
    apply ContDiffAt.differentiableAt _ (show (1 : ℕ∞ω) ≠ 0 by norm_num)
    apply ADM.contDiffAt_metric_iff.mpr
    intro a b
    have h := hR.fderiv_right (m := 1) (by norm_num)
    simpa only [JT,J,Matrix.transpose_apply,jacobian,matrixOf_apply,← coordinate_apply,Function.comp_def] using
      (coordinate b).contDiff.contDiffAt.comp p (h.clm_apply (contDiffAt_const (c := unit4 a)))
  have hg' := hg.hasFDerivAt.comp p hR'
  have hk' := hk.hasFDerivAt.comp p hR'
  rw [← hDeriv] at hk'
  have hLg := (hJT.hasFDerivAt.mul' hg').mul' hJ.hasFDerivAt
  have hLk := (hJT.hasFDerivAt.mul' hk').mul' hJ.hasFDerivAt
  change g (R p) = k (R p) at hValue
  simp only [Pi.mul_apply, Function.comp_apply, ← hValue] at hLg hLk
  exact ⟨by rw [pullMetric,pullMetric,hValue], hLg.fderiv.trans hLk.fderiv.symm⟩

theorem scalar_first_jet_comp_congr {φ ψ : Function4} {R : Four → Four} {p : Four}
    (hR : DifferentiableAt ℝ R p) (hφ : DifferentiableAt ℝ φ (R p))
    (hψ : DifferentiableAt ℝ ψ (R p)) (hDeriv : fderiv ℝ φ (R p) = fderiv ℝ ψ (R p)) :
    fderiv ℝ (φ ∘ R) p = fderiv ℝ (ψ ∘ R) p := by
  rw [(hφ.hasFDerivAt.comp p hR.hasFDerivAt).fderiv, (hψ.hasFDerivAt.comp p hR.hasFDerivAt).fderiv,hDeriv]

/-- The four physical data in coordinates where the restart section is a time
slice. The curvature sign is that of the first evolution equation, so in
unit lapse and zero shift the curvature is half the temporal metric derivative. -/
def boundarySliceData (g : Metric4) (φ : Function4) (t : ℝ) : CauchyData where
  metric r := spatialBlock (g (t,r))
  curvature r := Matrix.of fun i j =>
    lapseOf (g (t,r)) * connection g (t,r) 0 i.succ j.succ
  scalar r := φ (t,r)
  normalScalar r := fderiv ℝ φ (t,r)
    (admUnitNormal (lapseOf (g (t,r))) (WithLp.toLp 2 (shiftOf (g (t,r)))))

private theorem connection_of_first_jet {g k : Metric4} {p : Four}
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k p)
    (hv : g p = k p) (hd : fderiv ℝ g p = fderiv ℝ k p) (a i j : Index) :
    connection g p a i j = connection k p a i j := by
  have hEntry (x y z : Index) : d4 (fun q => g q y z) x p = d4 (fun q => k q y z) x p := by
    let L : Tensor →L[ℝ] ℝ :=
      ({toFun := fun M => M y z, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl} : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hg' := (L.hasFDerivAt.comp p hg.hasFDerivAt).fderiv
    have hk' := (L.hasFDerivAt.comp p hk.hasFDerivAt).fderiv
    rw [← hd] at hk'
    exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 x)) (hg'.trans hk'.symm)
  simp only [connection,hv,hEntry]

/-- In a common coordinate chart flattening a restart section, equality of
the pulled-back first jets gives all four coordinate Cauchy fields. -/
theorem boundarySliceData_of_first_jet {g k : Metric4} {φ ψ : Function4} {R : Four → Four}
    {t : ℝ} {r : Space3} (hR : ContDiffAt ℝ 2 R (t,r))
    (hg : ContDiffAt ℝ 1 g (R (t,r))) (hk : ContDiffAt ℝ 1 k (R (t,r)))
    (hφ : DifferentiableAt ℝ φ (R (t,r))) (hψ : DifferentiableAt ℝ ψ (R (t,r)))
    (hValue : g (R (t,r)) = k (R (t,r)))
    (hDeriv : fderiv ℝ g (R (t,r)) = fderiv ℝ k (R (t,r)))
    (hScalar : φ (R (t,r)) = ψ (R (t,r)))
    (hScalarDeriv : fderiv ℝ φ (R (t,r)) = fderiv ℝ ψ (R (t,r))) :
    let D := boundarySliceData (pullMetric R g) (φ ∘ R) t
    let D' := boundarySliceData (pullMetric R k) (ψ ∘ R) t
    D.metric r = D'.metric r ∧ D.curvature r = D'.curvature r ∧
      D.scalar r = D'.scalar r ∧ D.normalScalar r = D'.normalScalar r := by
  obtain ⟨hv,hd⟩ := pullMetric_first_jet_congr hR
    (hg.differentiableAt one_ne_zero) (hk.differentiableAt one_ne_zero) hValue hDeriv
  have hφd := scalar_first_jet_comp_congr (hR.differentiableAt (by norm_num)) hφ hψ hScalarDeriv
  have hg1 := (pullMetric_smoothAt (n := 1) hR hg).differentiableAt one_ne_zero
  have hk1 := (pullMetric_smoothAt (n := 1) hR hk).differentiableAt one_ne_zero
  refine ⟨congrArg spatialBlock hv,?_,hScalar,?_⟩
  · ext i j
    simp only [boundarySliceData,Matrix.of_apply,hv,connection_of_first_jet hg1 hk1 hv hd]
  · simp only [boundarySliceData,hv,hφd]

theorem pullMetric_pullMetric_at {g : Metric4} {H R : Four → Four} {p : Four}
    (hR : DifferentiableAt ℝ R p) (hH : DifferentiableAt ℝ H (R p)) :
    pullMetric R (pullMetric H g) p = pullMetric (H ∘ R) g p := by
  have hJ : jacobian (H ∘ R) p = jacobian H (R p) * jacobian R p := by
    rw [jacobian, (hH.hasFDerivAt.comp p hR.hasFDerivAt).fderiv, matrixOf_comp]
    rfl
  simp only [pullMetric,hJ,Matrix.transpose_mul,Function.comp_apply,Matrix.mul_assoc]

/-- An extension chart transports the complete coordinate restart data on a
flattened section lying in the relative closure of the known comparison. -/
theorem Identification.boundary_slice_data_of_flattening {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) {U V : Set Four}
    (hU : IsOpen U) (hV : IsOpen V) {H R : Four → Four}
    (hH : ContDiffOn ℝ 2 H U) (hR : ContDiffOn ℝ 2 R V)
    (hEq : EqOn H F.toFun (U ∩ F.source))
    (hAT : U ⊆ A.times ×ˢ univ) (hBT : MapsTo H U (B.times ×ˢ univ)) (hRU : MapsTo R V U)
    {t : ℝ} {r : Space3} (hp : (t,r) ∈ V) (hq : R (t,r) ∈ closure F.source) :
    let D := boundarySliceData (pullMetric R A.metric) (A.scalar ∘ R) t
    let D' := boundarySliceData (pullMetric (H ∘ R) B.metric) (B.scalar ∘ H ∘ R) t
    D.metric r = D'.metric r ∧ D.curvature r = D'.curvature r ∧
      D.scalar r = D'.scalar r ∧ D.normalScalar r = D'.normalScalar r := by
  let p : Four := (t,r)
  let q := R p
  let K := pullMetric H B.metric
  have hqU : q ∈ U := hRU hp
  have hAN := (hA.times_open.prod isOpen_univ).mem_nhds (hAT hqU)
  have hBN := (hB.times_open.prod isOpen_univ).mem_nhds (hBT hqU)
  have hRg : ContDiffAt ℝ 2 R p := hR.contDiffAt (hV.mem_nhds hp)
  have hHg : ContDiffAt ℝ 2 H q := hH.contDiffAt (hU.mem_nhds hqU)
  have hAm : ContDiffAt ℝ 1 A.metric q := ADM.contDiffAt_metric_iff.mpr fun i j =>
    ((hA.metric_smooth i j).of_le (by simp)).contDiffAt hAN
  have hBm : ContDiffAt ℝ 1 B.metric (H q) := ADM.contDiffAt_metric_iff.mpr fun i j =>
    ((hB.metric_smooth i j).of_le (by simp)).contDiffAt hBN
  have hKm : ContDiffAt ℝ 1 K q := pullMetric_smoothAt (n := 1) hHg hBm
  have hAs := (hA.scalar_smooth.contDiffAt hAN).differentiableAt (by simp)
  have hBs := (hB.scalar_smooth.contDiffAt hBN).differentiableAt (by simp)
  have hJs := Identification.boundary_field_first_jets_of_extension F hA hB hU hH hEq hAT hBT q ⟨hqU,hq⟩
  have hData := boundarySliceData_of_first_jet hRg hAm hKm hAs
    (hBs.comp q (hHg.differentiableAt (by norm_num))) hJs.1 hJs.2.1 hJs.2.2.1 hJs.2.2.2
  have hMetric : pullMetric R K =ᶠ[𝓝 p] pullMetric (H ∘ R) B.metric := by
    filter_upwards [hV.mem_nhds hp] with a ha
    exact pullMetric_pullMetric_at
      ((hR.contDiffAt (hV.mem_nhds ha)).differentiableAt (by norm_num))
      ((hH.contDiffAt (hU.mem_nhds (hRU ha))).differentiableAt (by norm_num))
  have hValue := hMetric.eq_of_nhds
  have hConn (a i j : Index) : connection (pullMetric R K) p a i j =
      connection (pullMetric (H ∘ R) B.metric) p a i j := by
    simp only [connection,hValue]
    have hd (x y z : Index) : d4 (fun w => pullMetric R K w y z) x p =
        d4 (fun w => pullMetric (H ∘ R) B.metric w y z) x p := by
      have hEntry : (fun w => pullMetric R K w y z) =ᶠ[𝓝 p]
          (fun w => pullMetric (H ∘ R) B.metric w y z) :=
        hMetric.mono fun _ he => congrArg (fun M : Tensor => M y z) he
      exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 x)) hEntry.fderiv_eq
    simp only [hd]
  refine ⟨hData.1.trans (congrArg spatialBlock hValue),hData.2.1.trans ?_,
    hData.2.2.1,hData.2.2.2.trans ?_⟩
  · ext i j
    change lapseOf (pullMetric R K p) * connection (pullMetric R K) p 0 i.succ j.succ =
      lapseOf (pullMetric (H ∘ R) B.metric p) * connection (pullMetric (H ∘ R) B.metric) p 0 i.succ j.succ
    rw [hValue,hConn]
  · change fderiv ℝ (B.scalar ∘ H ∘ R) p
      (admUnitNormal (lapseOf (pullMetric R K p)) (WithLp.toLp 2 (shiftOf (pullMetric R K p)))) =
      fderiv ℝ (B.scalar ∘ H ∘ R) p
        (admUnitNormal (lapseOf (pullMetric (H ∘ R) B.metric p))
          (WithLp.toLp 2 (shiftOf (pullMetric (H ∘ R) B.metric p))))
    rw [hValue]

end QG.Scalar.Geometry
