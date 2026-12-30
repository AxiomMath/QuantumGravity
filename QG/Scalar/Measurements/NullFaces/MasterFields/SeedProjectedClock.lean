import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockFlux

/-! The angular trace constraint for every physical harmonic of the marked cut. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedSphere_project_trace {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    {k : ℝ} {ℓ v : Function3} {T : Vector3} {B : Space3 → Mat3}
    (hℓ : ContDiffOn ℝ 2 ℓ U) (hT : ∀ i, ContDiffOn ℝ 1 (T i) U)
    (hB : ∀ i l, ContDiffOn ℝ 2 (fun n => B n i l) U)
    (hTF : ∀ n : Angle, TTproject n.val (B n.val) = B n.val)
    (hRow : ∀ n : Angle, 2 * v n.val =
      2*k*ℓ n.val - k*flatFaceSphereDiv (flatFaceSpherePartial ℓ) n.val +
        k*flatFaceSphereDiv (flatFaceSphereTensorDiv B) n.val + flatFaceSphereDiv T n.val) :
    2*readScalar H j v = (2+angular j)*k*readScalar H j ℓ +
      k*(∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) -
      (∫ n : Angle, ∑ i : Axis, T i n.val * sphereGradient (H.atMode j) n.val i ∂solid) := by
  let Y := H.atMode j
  let A := flatFaceSphereDiv (flatFaceSpherePartial ℓ)
  let C := flatFaceSphereDiv (flatFaceSphereTensorDiv B)
  let E := flatFaceSphereDiv T
  have hInt {f : Function3} (hf : ContDiffOn ℝ 0 f U) :
      Integrable (fun n : Angle => f n.val * Y n.val) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((hf.contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt).mul
        ((H.smooth j.degree j.component 0).continuous.continuousAt)
  have hA : ContDiffOn ℝ 0 A U :=
    flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => flatFaceSpherePartial_smoothOn hU (m := 1) hℓ i)
  have hC : ContDiffOn ℝ 0 C U :=
    flatFaceSphereDiv_smoothOn hU (k := 0) (fun i => flatFaceSphereDiv_smoothOn hU (k := 1) (fun l => hB l i))
  have hE : ContDiffOn ℝ 0 E U := flatFaceSphereDiv_smoothOn hU (k := 0) hT
  have hL := (hInt (hℓ.of_le (by decide : (0:ℕ∞ω) ≤ 2))).const_mul (2*k)
  have hAI := (hInt hA).const_mul k
  have hCI := (hInt hC).const_mul k
  have he (n : Angle) : 2*(v n.val*Y n.val) =
      2*k*(ℓ n.val*Y n.val) - k*(A n.val*Y n.val) + k*(C n.val*Y n.val) + E n.val*Y n.val := by
    linear_combination Y n.val * hRow n
  rw [show 2 * readScalar H j v = ∫ n : Angle, 2*(v n.val*Y n.val) ∂solid from
    (integral_const_mul 2 _).symm, integral_congr_ae (.of_forall he)]
  erw [integral_add ((hL.sub hAI).add hCI) (hInt hE), integral_add (hL.sub hAI) hCI, integral_sub hL hAI]
  simp only [integral_const_mul]
  change 2*k*readScalar H j ℓ-k*readScalar H j A+k*readScalar H j C+readScalar H j E = _
  rw [seedSphere_laplacian_read hU hSphere H j hℓ,
    flatFaceSphereTensorDiv_trace_adjoint hU hSphere H j hB hTF,
    seedSphere_div_read hU hSphere H j hT]
  ring

/-- The literal clock read obeys the curved angular trace constraint. The
coefficient of the raw shape is defined at every harmonic, including degrees
zero and one. The ordinary radial derivative includes the rim endpoint. -/
theorem SeedDiamondRawInputs.signedGreen_projectedClock
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex) {r : ℝ}, r ∈ Ioc 0 D.rim →
        HasDerivAt (seedProjectedClock D H j v.1)
          (((2+angular j)*D.k (0,r)*seedProjectedLapse D H j v.1 r +
            D.k (0,r)* (c.gamma*polarA c (angular j)*(rawEven D H v j r 0/r)) -
            angular j*deriv (fun s => s^4*seedProjectedShift D H j v.1 s) r / r^2)/2) r := by
  intro D J R A hR hA ξ v hGauge hBondi H j r hr
  let a : QuotientPoint := (0,r)
  let ℓ (n : Space3) := seedRicciLapse D v.1 (a,n)
  let B (n : Space3) := seedSphereBlock D v.1 (a,n)
  let T := seedSphereClockFlux D v.1 r
  have hp := D.chart.2.1 hr
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hFields (s : ℝ) (hs : (0,s) ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) (k : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := ((0,s),n)) hs (hReg (0,s) hs n hn k).1
      (P.seedSphere_V_contDiffAt hχ hz (0,s) hs k)
  have hC := seedSphere_clock_hasDerivAt D H j v.1 (r := r) (by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (D.chart.1.mem_nhds hp)] with s hs
    exact ⟨hs,fun n => ⟨(hFields s hs n.val (mem_sphere_zero_iff_norm.mp n.property) 1).1,
      (hFields s hs n.val (mem_sphere_zero_iff_norm.mp n.property) 1).2.1⟩⟩)
  have hDiffL (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 2 ℓ n :=
    (hFields r hp n hn 2).1.comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hDiffB (n : Space3) (hn : ‖n‖ = 1) (i l : Axis) : ContDiffAt ℝ 2 (fun n => B n i l) n :=
    (seedSphere_block_contDiffAt D v.1 hp (hReg a hp n hn 2).1 i l).comp n
      (contDiffAt_const.prodMk contDiffAt_id)
  have hDiffT (n : Space3) (hn : ‖n‖ = 1) (i : Axis) : ContDiffAt ℝ 1 (T i) n := by
    have hm := (hFields r hp n hn 2).2.2 i
    have hd := ((hm.fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n
        (contDiffAt_const.prodMk contDiffAt_id)
    have hh := (hm.of_le (show (1:ℕ∞ω) ≤ 2 by decide)).comp n (contDiffAt_const.prodMk contDiffAt_id)
    exact hd.add ((contDiffAt_const.mul hh).div_const r)
  let U : Set Space3 := { n | ContDiffAt ℝ 2 ℓ n ∧
    (∀ i l : Axis, ContDiffAt ℝ 2 (fun w => B w i l) n) ∧ ∀ i : Axis, ContDiffAt ℝ 1 (T i) n }
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun n hn => by
    exact (hn.1.eventually (by decide)).and
      ((eventually_all.mpr fun i => eventually_all.mpr fun l => (hn.2.1 i l).eventually (by decide)).and
        (eventually_all.mpr fun i => (hn.2.2 i).eventually (by decide)))
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => by
    have h := mem_sphere_zero_iff_norm.mp hn
    exact ⟨hDiffL n h,hDiffB n h,hDiffT n h⟩
  have hTrace := seedSphere_project_trace (k := D.k a)
    (v := fun n => deriv (fun s => seedRicciClock D v.1 ((0,s),n)) r) hU hSphere H j (fun _ hn => hn.1.contDiffWithinAt)
    (fun i _ hn => (hn.2.2 i).contDiffWithinAt) (fun i l _ hn => (hn.2.1 i l).contDiffWithinAt)
    (fun n => (seedSphere_block_screen D v.1 hp (mem_sphere_zero_iff_norm.mp n.property)
      (hReg a hp n.val (mem_sphere_zero_iff_norm.mp n.property) 2).2.2 hBondi).2)
    (fun n => P.signedGreen_seedSphere_clock hχ hz hR hA hGauge hBondi r hp n.val
      (mem_sphere_zero_iff_norm.mp n.property))
  rw [seedSphere_block_read D H j v hr.1.ne', seedSphere_clockFlux_read D H j v.1 hr.1.ne'
    (fun n => (hFields r hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).2.2)] at hTrace
  change 2*readScalar H j (fun n => deriv (fun s => seedRicciClock D v.1 ((0,s),n)) r) =
    (2+angular j)*D.k (0,r)*seedProjectedLapse D H j v.1 r +
      D.k (0,r)*(c.gamma*polarA c (angular j)*(rawEven D H v j r 0/r)) -
      angular j*deriv (fun s => s^4*seedProjectedShift D H j v.1 s) r/r^2 at hTrace
  exact hC.congr_deriv (by linarith only [hTrace])

end QG.Scalar.Laboratory
