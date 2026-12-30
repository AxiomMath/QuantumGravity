import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedSphere

/-! The mixed constraint projected onto the physical odd curl. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond Bondi polarGauge φr)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceSphereDiv_smoothOn from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciHarmonic

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedSphere_project_odd_mixed {U : Set Space3} (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) 1 ⊆ U) (H : Harmonics) (j : ModeIndex)
    {r σ : ℝ} {ℓ ℓ₁ ψ : Function3} {Q : Vector3} {B : Space3 → Mat3}
    (hℓ : ContDiffOn ℝ 1 ℓ U) (hℓ₁ : ContDiffOn ℝ 1 ℓ₁ U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hB : ∀ i l, ContDiffOn ℝ 1 (fun n => B n i l) U)
    (hTF : ∀ n : Angle, (B n.val)ᵀ = B n.val ∧ TTproject n.val (B n.val) = B n.val)
    (hRow : ∀ (n : Angle) (i : Axis), Q i n.val+(2/r)*flatFaceSpherePartial ℓ i n.val -
      flatFaceSpherePartial ℓ₁ i n.val + flatFaceSphereTensorDiv B i n.val =
        σ*flatFaceSpherePartial ψ i n.val) :
    (∫ n : Angle, ∑ i : Axis, Q i n.val*oddCurl (H.atMode j) n.val i ∂solid) =
      (∫ n : Angle, dot3 (B n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) / 2 := by
  let G := oddCurl (H.atMode j)
  let g (f : Function3) (n : Angle) := ∑ i : Axis, flatFaceSpherePartial f i n.val*G n.val i
  let T (n : Angle) := ∑ i : Axis, flatFaceSphereTensorDiv B i n.val*G n.val i
  have hG (n : Angle) (i : Axis) : ContinuousAt (fun w => G w i) n.val :=
    (seedOddCurl_contDiffAt H j i n.val).continuousAt
  have hI {f : Function3} (hf : ContDiffOn ℝ 1 f U) : Integrable (g f) solid :=
    integrable_finsetSum _ fun i _ => flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSpherePartial_smoothOn hU (m := 0) hf i).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hG n i)
  have hT : Integrable T solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSphereDiv_smoothOn hU (k := 0) (fun l => hB l i)).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hG n i)
  have he (n : Angle) : (∑ i : Axis, Q i n.val*G n.val i) =
      σ*g ψ n - (2/r)*g ℓ n + g ℓ₁ n - T n := by
    simp only [g,T,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination G n.val i * hRow n i
  rw [integral_congr_ae (.of_forall he)]
  erw [integral_sub ((((hI hψ).const_mul σ).sub ((hI hℓ).const_mul (2/r))).add (hI hℓ₁)) hT,
    integral_add (((hI hψ).const_mul σ).sub ((hI hℓ).const_mul (2/r))) (hI hℓ₁),
    integral_sub ((hI hψ).const_mul σ) ((hI hℓ).const_mul (2/r))]
  simp only [integral_const_mul]
  change σ*(∫ n : Angle, g ψ n ∂solid)-(2/r)*(∫ n : Angle, g ℓ n ∂solid)+
    (∫ n : Angle, g ℓ₁ n ∂solid)-(∫ n : Angle, T n ∂solid) = _
  have hRead {f : Function3} (hf : ContDiffOn ℝ 1 f U) :
      (∫ n : Angle, g f n ∂solid) = 0 :=
    seedSphere_gradient_oddCurl hU hSphere (H.smooth j.degree j.component 2) hf
  have hReadT : (∫ n : Angle, T n ∂solid) =
      -(∫ n : Angle, dot3 (B n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) / 2 :=
    flatFaceSphereTensorDiv_oddCurl_adjoint hU hSphere H j hB hTF
  rw [hRead hψ,hRead hℓ,hRead hℓ₁,hReadT]
  ring

/-- The odd mixed equation for the literal moved Green shift and shear. -/
theorem SeedDiamondRawInputs.signedGreen_projectedOddMixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd → ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
        HasDerivAt (fun s => s^4*deriv (seedProjectedOddShift D H j v.1) s / D.k (0,s))
          (r^2 * (angular j - 2) *
            deriv (fun s => seedProjectedOddShear D H j v.1 (0,s) / s^2) r) r := by
  intro D J R A hR hA ξ v hGauge hBondi H j hj r hr
  have hDegree : (2 : ℝ) ≤ j.degree := by
    exact_mod_cast j.high (by simp [hj])
  have hAngle₆ : 6 ≤ angular j := by
    unfold angular
    nlinarith [mul_nonneg (sub_nonneg.mpr hDegree) (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  have hAngular : 0 < angular j := by linarith
  have hAngular₂ : angular j - 2 ≠ 0 := by linarith
  let a : QuotientPoint := (0,r)
  let L := seedRicciLapse D v.1
  let ℓ (n : Space3) := L (a,n)
  let ℓ₁ (n : Space3) := flatRicciCutDerivative L (a,n)
  let B₁ (n : Space3) := seedSphereBlockJet D v.1 (a,n)
  let ψ (n : Space3) := seedSphereScalar D v.2 (a,n)
  let Q := seedSphereMixedFlux D v.1 r
  have hp := D.chart.2.1 hr
  have hk := (D.chart.2.2.2 a hp).1.ne'
  have hR' := hr.1.ne'
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hMetric (a : QuotientPoint) (ha : a ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q a n) ∧ (v.1 (radialMap D.q a n)).IsSymm :=
    ⟨(hReg a ha n hn 2).1,(hReg a ha n hn 2).2.2⟩
  have hFields (s : ℝ) (hs : (0,s) ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := ((0,s),n)) hs (hMetric (0,s) hs n hn).1
      (P.seedSphere_V_contDiffAt hχ hz (0,s) hs 2)
  have hNear : ∀ᶠ s in 𝓝 r, (0,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
  have hK : DifferentiableAt ℝ (fun s => D.k (0,s)) r :=
    (((D.chart.2.2.1 1).2.1.contDiffAt (D.chart.1.mem_nhds hp)).comp r
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one
  have hQ := seedSphere_oddMixedFlux_hasDerivAt D H j v.1 hR' hAngular.ne' hk hK
    (hNear.mono fun s hs n => (hFields s hs n.val (mem_sphere_zero_iff_norm.mp n.property)).2.2)
  have hL (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 2 L (a,n) := (hFields r hp n hn).1
  have hB (n : Space3) (hn : ‖n‖ = 1) (i l : Axis) : ContDiffAt ℝ 2
      (fun p => seedSphereBlock D v.1 p i l) (a,n) :=
    seedSphere_block_contDiffAt D v.1 (p := (a,n)) hp (hMetric a hp n hn).1 i l
  have hBRead := seedSphere_oddBlockJet_hasDerivAt D H j v.1 hR' hAngular.ne' hAngular₂
    (fun n i l => (hB n.val (mem_sphere_zero_iff_norm.mp n.property) i l).of_le (by decide))
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun w : Space3 => (a,w)) n := contDiffAt_const.prodMk contDiffAt_id
  have hAt (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 1 ℓ n ∧ ContDiffAt ℝ 1 ℓ₁ n ∧
      ContDiffAt ℝ 1 ψ n ∧ ∀ i l : Axis, ContDiffAt ℝ 1 (fun w => B₁ w i l) n := by
    refine ⟨((hL n hn).of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp n (hLine n), ?_, ?_, fun i l => ?_⟩
    · exact (((hL n hn).fderiv_right (m := 1) (by decide)).clm_apply
        (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n (hLine n)
    · exact (seedSphere_scalar_contDiffAt D v.2 (p := (a,n)) hp (hReg a hp n hn 1).2.1).comp n (hLine n)
    · exact (((hB n hn i l).fderiv_right (m := 1) (by decide)).clm_apply
        (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n (hLine n)
  let U : Set Space3 := { n | ContDiffAt ℝ 1 ℓ n ∧ ContDiffAt ℝ 1 ℓ₁ n ∧ ContDiffAt ℝ 1 ψ n ∧
    ∀ i l : Axis, ContDiffAt ℝ 1 (fun w => B₁ w i l) n }
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun n hn =>
    (hn.1.eventually (by decide)).and ((hn.2.1.eventually (by decide)).and
      ((hn.2.2.1.eventually (by decide)).and
        (eventually_all.mpr fun i => eventually_all.mpr fun l => (hn.2.2.2 i l).eventually (by decide))))
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hAt n (mem_sphere_zero_iff_norm.mp hn)
  have hRow := seedSphere_project_odd_mixed (r := r) (σ := c.gamma*φr D r) (Q := Q) hU hSphere H j
    (fun _ hn => hn.1.contDiffWithinAt) (fun _ hn => hn.2.1.contDiffWithinAt)
    (fun _ hn => hn.2.2.1.contDiffWithinAt) (fun i l _ hn => (hn.2.2.2 i l).contDiffWithinAt)
    (fun n => seedSphere_blockJet_screen D v.1 hBondi hMetric hp (mem_sphere_zero_iff_norm.mp n.property))
    (fun n => P.signedGreen_seedSphere_mixed hχ hz hR hA hGauge hBondi hp n.val
      (mem_sphere_zero_iff_norm.mp n.property))
  refine hQ.congr_deriv ?_
  change r^2/angular j*(∫ n : Angle, ∑ i : Axis, Q i n.val*oddCurl (H.atMode j) n.val i ∂solid) = _
  rw [hRow, ← hBRead.deriv, deriv_const_mul_field]
  field_simp [hAngular.ne']

end QG.Scalar.Laboratory
