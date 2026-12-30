import QG.Scalar.Geometry.Spacetime.HarmonicRestartComparison
import QG.Scalar.Geometry.Spacetime.BoundaryRestartData
import QG.Scalar.Geometry.Spacetime.ChartComparison
import QG.Scalar.Geometry.Spacetime.HarmonicSpatialCurvature

/-! The full equations and the matched first jets in a flattened chart. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Canonical.CommonDevelopment Gauge

theorem EinsteinScalarOn.monotone {c : Constants} {g : Metric4} {φ : Function4} {U V : Set Four}
    (h : EinsteinScalarOn c g φ U) (hVU : V ⊆ U) : EinsteinScalarOn c g φ V :=
  ⟨fun i j => (h.metric_smooth i j).mono hVU, h.scalar_smooth.mono hVU,
    fun q hq => h.symmetric q (hVU hq), fun q hq => h.invertible q (hVU hq),
    fun q hq => h.equation q (hVU hq)⟩

/-- The full uncontracted Einstein–scalar system is preserved by a smooth
local change of coordinates, without a harmonic gauge requirement. -/
theorem EinsteinScalarOn.pullback {c : Constants} {g : Metric4} {φ : Function4} {U : Set Four}
    (h : EinsteinScalarOn c g φ U) (R : OpenPartialHomeomorph Four Four)
    (hU : R.target ⊆ U)
    (hR : ∀ n : ℕ, ContDiffOn ℝ n R R.source ∧ ContDiffOn ℝ n R.symm R.target) :
    EinsteinScalarOn c (pullMetric R g) (φ ∘ R) R.source := by
  have hT := h.monotone hU
  have hg (n : ℕ) : ContDiffOn ℝ n g R.target :=
    contDiffOn_metric_of_entries R.open_target fun i j => (hT.metric_smooth i j).of_le (by simp)
  have hJ (p : Four) (hp : p ∈ R.source) : IsUnit (jacobian R p).det :=
    inverseJacobian_isUnit R.symm hp
      (((hR 1).2.contDiffAt (R.open_target.mem_nhds (R.map_source hp))).differentiableAt one_ne_zero)
      (((hR 1).1.contDiffAt (R.open_source.mem_nhds hp)).differentiableAt one_ne_zero)
  refine ⟨fun i j => contDiffOn_infty.mpr fun n p hp => ?_,?_,?_,?_,?_⟩
  · have hval := pullMetric_smoothAt ((hR (n+1)).1.contDiffAt (R.open_source.mem_nhds hp))
      ((hg n).contDiffAt (R.open_target.mem_nhds (R.map_source hp)))
    exact ((ADM.contDiffAt_metric_iff.mp hval) i j).contDiffWithinAt
  · exact contDiffOn_infty.mpr fun n =>
      (hT.scalar_smooth.of_le (by simp)).comp (hR n).1 R.mapsTo
  · intro p hp
    change (pullMetric R g p)ᵀ = pullMetric R g p
    simp only [pullMetric, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      (hT.symmetric (R p) (R.map_source hp)).eq]
  · exact fun p hp => pullMetric_isUnit (hJ p hp) (hT.invertible _ (R.map_source hp))
  · intro p hp
    have hq := R.map_source hp
    exact fieldEq_pullback_on R.open_source R.open_target hp hq (hR 3).1 (hg 2)
      (hT.scalar_smooth.of_le (by simp)) (fun q hq' => hT.symmetric q hq')
      (hJ p hp) (hT.invertible _ hq) (hT.equation _ hq)

/-- Pointwise matrix derivative equality gives the component derivatives
used in the harmonic Cauchy comparison. -/
theorem metric_entry_fderiv_eq {g k : Metric4} {p : Four}
    (hg : DifferentiableAt ℝ g p) (hk : DifferentiableAt ℝ k p)
    (he : fderiv ℝ g p = fderiv ℝ k p) (i j : Index) :
    fderiv ℝ (fun q => g q i j) p = fderiv ℝ (fun q => k q i j) p := by
  let L : Tensor →L[ℝ] ℝ :=
    ({toFun := fun M => M i j, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl} : Tensor →ₗ[ℝ] ℝ).toContinuousLinearMap
  have e₁ := (L.hasFDerivAt.comp p hg.hasFDerivAt).fderiv
  have e₂ := (L.hasFDerivAt.comp p hk.hasFDerivAt).fderiv
  exact e₁.trans ((congrArg (fun D => L.comp D) he).trans e₂.symm)


/-- The metric and scalar first jets still match after a common, smooth
flattening of a section lying in the closure of the known comparison. -/
theorem Identification.boundary_first_jets_after_flattening {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) {U V : Set Four} (hU : IsOpen U) (hV : IsOpen V)
    {H R : Four → Four} (hH : ContDiffOn ℝ 2 H U) (hR : ContDiffOn ℝ 2 R V)
    (hEq : EqOn H F.toFun (U ∩ F.source)) (hAT : U ⊆ A.times ×ˢ univ)
    (hBT : MapsTo H U (B.times ×ˢ univ)) (hRU : MapsTo R V U)
    {p : Four} (hp : p ∈ V) (hq : R p ∈ closure F.source) :
    let g := pullMetric R A.metric
    let k := pullMetric (H ∘ R) B.metric
    let φ := A.scalar ∘ R
    let ψ := B.scalar ∘ H ∘ R
    g p = k p ∧
      (∀ i j, fderiv ℝ (fun q => g q i j) p = fderiv ℝ (fun q => k q i j) p) ∧
      φ p = ψ p ∧ fderiv ℝ φ p = fderiv ℝ ψ p := by
  intro g k φ ψ
  let q := R p
  let K := pullMetric H B.metric
  have hqU := hRU hp
  have hAN := (hA.times_open.prod isOpen_univ).mem_nhds (hAT hqU)
  have hBN := (hB.times_open.prod isOpen_univ).mem_nhds (hBT hqU)
  have hRa := hR.contDiffAt (hV.mem_nhds hp)
  have hHa := hH.contDiffAt (hU.mem_nhds hqU)
  have hAm : ContDiffAt ℝ 1 A.metric q := ADM.contDiffAt_metric_iff.mpr fun i j =>
    ((hA.metric_smooth i j).of_le (by simp)).contDiffAt hAN
  have hBm : ContDiffAt ℝ 1 B.metric (H q) := ADM.contDiffAt_metric_iff.mpr fun i j =>
    ((hB.metric_smooth i j).of_le (by simp)).contDiffAt hBN
  have hKm := pullMetric_smoothAt (n := 1) hHa hBm
  have hAs := (hA.scalar_smooth.contDiffAt hAN).differentiableAt (by simp)
  have hBs := (hB.scalar_smooth.contDiffAt hBN).differentiableAt (by simp)
  obtain ⟨hv,hd,hsv,hsd⟩ := Identification.boundary_field_first_jets_of_extension F hA hB hU hH hEq hAT hBT q ⟨hqU,hq⟩
  obtain ⟨hm,hm'⟩ := pullMetric_first_jet_congr hRa (hAm.differentiableAt one_ne_zero)
    (hKm.differentiableAt one_ne_zero) hv hd
  have hComp : pullMetric R K =ᶠ[𝓝 p] k := by
    filter_upwards [hV.mem_nhds hp] with w hw
    exact pullMetric_pullMetric_at ((hR.contDiffAt (hV.mem_nhds hw)).differentiableAt (by norm_num))
      ((hH.contDiffAt (hU.mem_nhds (hRU hw))).differentiableAt (by norm_num))
  have hg := (pullMetric_smoothAt (n := 1) hRa hAm).differentiableAt one_ne_zero
  have hk := (pullMetric_smoothAt (n := 1) hRa hKm).differentiableAt one_ne_zero
  have hs := scalar_first_jet_comp_congr (hRa.differentiableAt (by norm_num)) hAs
    (hBs.comp q (hHa.differentiableAt (by norm_num))) hsd
  refine ⟨hm.trans hComp.eq_of_nhds,fun i j => ?_,hsv,hs⟩
  have hc : (fun w => pullMetric R K w i j) =ᶠ[𝓝 p] fun w => k w i j :=
    hComp.mono fun w hw => congrArg (fun M : Tensor => M i j) hw
  exact (metric_entry_fderiv_eq hg hk hm' i j).trans hc.fderiv_eq


theorem spatialBlock_posDef_of_spacelike {G : Tensor} (hSymm : G.IsSymm)
    (hSpace : ∀ v : Space3, v ≠ 0 → 0 < metricPair G (0,v) (0,v)) :
    (spatialBlock G).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr ?_,?_⟩
  · ext i j
    exact hSymm.apply i.succ j.succ
  · intro u hu
    let v : Space3 := WithLp.toLp 2 u
    have hv : v ≠ 0 := fun he => hu (congrArg (WithLp.ofLp) he)
    have h := hSpace v hv
    have he : metricPair G (0,v) (0,v) = star u ⬝ᵥ (spatialBlock G *ᵥ u) := by
      rw [spatial_metricPair]
      simp only [tensorPair, Matrix.of_apply, dotProduct, mulVec, Pi.star_apply, star_trivial,
        Finset.mul_sum, v]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change G i.succ j.succ * u i * u j = u i * (G i.succ j.succ * u j)
        ring
    exact he ▸ h

theorem blockLapseSq_pos_of_timelike_vertical {G : Tensor}
    (h : (spatialBlock G).PosDef) (ht : G 0 0 < 0) : 0 < ADM.blockLapseSq G := by
  let u : Axis → ℝ := fun i => G 0 i.succ
  have hu : 0 ≤ u ⬝ᵥ ((spatialBlock G)⁻¹ *ᵥ u) := by
    by_cases he : u = 0
    · simp [he]
    · exact (by
        simpa only [star_trivial] using
          ((Matrix.posDef_iff_dotProduct_mulVec.mp h.inv).2 he).le)
  exact sub_pos.mpr (ht.trans_le hu)

end QG.Scalar.Geometry
