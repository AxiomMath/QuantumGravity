import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound

/-! Growth and regularity of the raw modes at the null vertex. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFluxScalar stationFluxShear stationFluxScaledScalar stationFluxScaledShear
  stationFluxMode_eq_angularRead stationFluxRadii stationFluxCut_regular stationFluxCut_scaled_regular
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngularCut
open private stationFlux_radial_modes_bound stationFlux_square_sum_le
  from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound
open private stationFlux_vertex_bound from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialVertex
open private stationFluxMode_hasDerivAt from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAngular
open private matrixEntryCLM from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation
open private FocusingTensorFiber.smul from QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b τ : ℝ} {χ : Test} {θ : Param} {z : Label}

private theorem stationFlatWronskian_growth
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∃ C ≥ (0 : ℝ), ∀ j r, r ∈ Ioc 0 D.rim → ‖stationFluxMode D v j r‖ ≤ C*r := by
  intro D J R A hR hA ξ v hGauge hBondi
  let s := stationFluxScalar D v
  let T (p : ℝ × Space3) := p.1⁻¹ • stationFluxScaledShear D v p
  have h (r : ℝ) (hr : r ∈ Ioc 0 D.rim) (n : Angle) :=
    stationFluxCut_regular P hχ hz hR hA hGauge hBondi r (D.chart.2.1 hr) n
  have hS (r : ℝ) (hr : r ∈ Ioc 0 D.rim) (n : Angle) : ContDiffAt ℝ 2 s (r,n.val) := (h r hr n).1
  have hT (r : ℝ) (hr : r ∈ Ioc 0 D.rim) (n : Angle) : ContDiffAt ℝ 2 T (r,n.val) :=
    (contDiffAt_fst.inv hr.1.ne').smul
      (stationFluxCut_scaled_regular D v (D.chart.2.1 hr) n (h r hr n)).2.1
  have hTf (r : ℝ) (hr : r ∈ Ioc 0 D.rim) (n : Angle) : FocusingTensorFiber n (T (r,n.val)) :=
    FocusingTensorFiber.smul
      (stationFluxCut_scaled_regular D v (D.chart.2.1 hr) n (h r hr n)).2.2 r⁻¹
  obtain ⟨_,δ,hδ,_,_,_,_,_,_,_,⟨S,hS₀,hSeq⟩,hBlock,_⟩ := hGauge
  choose G hG₀ hGeq using hBlock
  let cut (p : ℝ × Space3) : QuotientPoint × Space3 := ((0,p.1),p.2)
  let E (p : ℝ × Space3) := S (cut p)
  let B (p : ℝ × Space3) : Mat3 := (c.kappa⁻¹ * p.1^2) • Matrix.of fun i j => G i j (cut p)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hc (n : Angle) : ContDiffAt ℝ 2 cut (0,n.val) :=
    (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd
  have hE (n : Angle) : ContDiffAt ℝ 2 E (0,n.val) :=
    (hS₀ n.val (mem_sphere_zero_iff_norm.mp n.property) 0 h0 2).comp (0,n.val) (hc n)
  have hB (n : Angle) : ContDiffAt ℝ 2 B (0,n.val) := by
    let L := (Matrix.ofLinearEquiv ℝ : (Axis → Axis → ℝ) ≃ₗ[ℝ] Mat3).toContinuousLinearEquiv
    have he : ContDiffAt ℝ 2 (fun p i j => G i j (cut p)) (0,n.val) :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        (hG₀ i j n.val (mem_sphere_zero_iff_norm.mp n.property) 0 h0 2).comp (0,n.val) (hc n)
    exact (contDiffAt_const.mul (contDiffAt_fst.pow 2)).smul (L.contDiff.contDiffAt.comp _ he)
  have hEqE (r : ℝ) (hr : r ∈ Ioo 0 δ) (n : Angle) : E (r,n.val) = s (r,n.val) :=
    hSeq (0,r) ⟨h0,hr⟩ n.val (mem_sphere_zero_iff_norm.mp n.property)
  have hEqB (r : ℝ) (hr : r ∈ Ioo 0 δ) (n : Angle) : B (r,n.val) = T (r,n.val) := by
    ext i k
    change (c.kappa⁻¹*r^2) * G i k ((0,r),n.val) =
      r⁻¹*((c.kappa*r)⁻¹ * QG.Canonical.Null.tangentBlock D v.1 (0,r) n.val i k)
    rw [hGeq i k (0,r) ⟨h0,hr⟩ n.val (mem_sphere_zero_iff_norm.mp n.property)]
    field_simp [(QG.Geometry.kappa_pos c).ne',hr.1.ne']
    rfl
  obtain ⟨M,hM,hBE⟩ := stationFlux_vertex_bound hδ hS hE hEqE
  obtain ⟨N,hN,hBT⟩ := stationFlux_vertex_bound hδ hT hB hEqB
  let C := Real.sqrt (solid.real univ * (2*(max M N)^2))
  refine ⟨C,Real.sqrt_nonneg _,fun j r hr => ?_⟩
  have hLine : Continuous (fun n : Angle => (r,n.val)) :=
    continuous_const.prodMk continuous_subtype_val
  have hSc : Continuous (fun n : Angle => s (r,n.val)) := by
    apply continuous_iff_continuousAt.mpr
    intro n
    exact (hS r hr n).continuousAt.comp' (f := fun a : Angle => (r,a.val)) hLine.continuousAt
  have hTc : ∀ i k, Continuous (fun n : Angle => T (r,n.val) i k) := by
    intro i k
    apply continuous_iff_continuousAt.mpr
    intro n
    exact (matrixEntryCLM i k).continuous.continuousAt.comp'
      ((hT r hr n).continuousAt.comp' (f := fun a : Angle => (r,a.val)) hLine.continuousAt)
  have hsq : (stationFluxAngularRead (fun n => s (r,n)) (fun n => T (r,n)) j)^2 ≤
      solid.real univ * (2*(max M N)^2) := by
    simpa only [Finset.sum_singleton] using stationFlux_square_sum_le (s := fun n => s (r,n))
      (T := fun n => T (r,n)) (M := max M N) hSc hTc (hTf r hr)
      (fun n => (hBE r hr n).1.trans (le_max_left _ _)) (fun n => (hBT r hr n).1.trans (le_max_right _ _)) {j}
  have hbd : ‖stationFluxAngularRead (fun n => s (r,n)) (fun n => T (r,n)) j‖ ≤ C := by
    simpa only [C,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Real.sqrt_le_sqrt hsq
  have hScale (n : Space3) : stationFluxScaledShear D v (r,n) = r • T (r,n) := by
    change _ = r • (r⁻¹ • (stationFluxScaledShear D v (r,n)))
    rw [smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]
  have he : stationFluxMode D v j r = r * stationFluxAngularRead (fun n => s (r,n)) (fun n => T (r,n)) j := by
    rw [stationFluxMode_eq_angularRead]
    by_cases hj : j.type = .scalar
    · simp only [stationFluxAngularRead,hj,ite_true,stationFluxScaledScalar,s,readScalar,mul_assoc,
        integral_const_mul]
    · simp only [stationFluxAngularRead,hj,ite_false,hScale,readTensor,QG.Geometry.dot3_scale,
        integral_const_mul]
  rw [he,norm_mul,Real.norm_of_nonneg hr.1.le,mul_comm C r]
  exact mul_le_mul_of_nonneg_left hbd hr.1.le

private theorem stationFlatWronskian_mode_data
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ j, let f := stationFluxMode D v j
        ContinuousOn f (Icc 0 D.rim) ∧ f 0 = 0 ∧
        (∀ r ∈ Ioo 0 D.rim, DifferentiableAt ℝ f r) ∧
        ∃ C ≥ (0 : ℝ), (∀ r ∈ Ioc 0 D.rim, ‖f r‖ ≤ C*r) ∧
          ∀ r ∈ Ioo 0 D.rim, ‖deriv f r‖ ≤ C := by
  intro D J R A hR hA ξ v hG hB j f
  obtain ⟨M,hM,hGrowth⟩ := stationFlatWronskian_growth P hχ hz hR hA hG hB
  obtain ⟨_,C,_,hDb⟩ := stationFlux_radial_modes_bound P hχ hz hR hA hG hB
  have hRaw (r : ℝ) (hr : r ∈ stationFluxRadii D) (n : Angle) :=
    stationFluxCut_scaled_regular D v hr n (stationFluxCut_regular P hχ hz hR hA hG hB r hr n)
  have hD (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : DifferentiableAt ℝ f r :=
    (stationFluxMode_hasDerivAt D v (D.chart.2.1 hr) (fun t ht n => (hRaw t ht n).1)
      (fun t ht n => (hRaw t ht n).2.1) j).differentiableAt
  have h₀ : f 0 = 0 := by
    unfold f stationFluxMode
    split <;> simp
  refine ⟨?_,h₀,fun r hr => hD r (Ioo_subset_Ioc_self hr),
    max M (Real.sqrt C),hM.trans (le_max_left _ _),?_,?_⟩
  · intro r hr
    rcases hr.1.eq_or_lt with he | hp
    · subst r
      rw [ContinuousWithinAt,h₀]
      apply squeeze_zero_norm' (a := fun t => M*t)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rcases ht.1.eq_or_lt with hEq | hPos
        · rw [← hEq,h₀]; simp
        · exact hGrowth j t ⟨hPos,ht.2⟩
      · simpa only [mul_zero,id_eq] using
          tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
            Tendsto (fun t : ℝ => t) (𝓝[Icc 0 D.rim] 0) (𝓝 0))
    · exact (hD r ⟨hp,hr.2⟩).continuousAt.continuousWithinAt
  · exact fun r hr => (hGrowth j r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
  · intro r hr
    have h : (deriv f r)^2 ≤ C := by
      simpa only [Finset.sum_singleton] using (hDb {j} r (Ioo_subset_Ioc_self hr)).2
    exact (by simpa only [Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Real.sqrt_le_sqrt h :
      ‖deriv f r‖ ≤ Real.sqrt C).trans (le_max_right _ _)

end QG.Scalar.Laboratory
