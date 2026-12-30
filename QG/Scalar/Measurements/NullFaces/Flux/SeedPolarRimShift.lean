import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge

/-! The original projected shift on a quotient collar of the marked rim. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame lie Harmonics ModeIndex
  angular readScalar sphereGradient)
open QG.Canonical.Null (Bondi completeIn polarGauge tangentMix)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceRimGradient_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieGradient
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation
open private flatRicciVectorMoment_integrable from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciLiteralRows
open private flatFaceSpherePartial_smoothOn from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem SeedDiamondRawInputs.signedGreen_rimShift
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := ScalarModel.Null.movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      let X := P.polarLieCoordinate ξ
      let α := seedPolarLieAlpha H j X
      let β := seedPolarLieBeta H j X
      let y := seedPolarLieY H j X
      ∀ᶠ r in 𝓝 D.rim, seedProjectedShift D H j v.1 r =
        -fderiv ℝ y (0,r) (1,0) + D.k (0,r)/r^2*(D.V (0,r)/r*α (0,r)+β (0,r)) := by
  intro D J R A hJ hR hA ξ v hGauge H j hj X α β y
  have hLine : Continuous (fun r : ℝ => ((0:ℝ),r)) := continuous_const.prodMk continuous_id
  have hCollar := hLine.continuousAt.eventually (P.signedGreen_rimLie hχ hz hJ hR hA ξ)
  filter_upwards [hCollar] with r hr
  let a : QuotientPoint := (0,r)
  change a ∈ D.patch ∧ _ at hr
  have hr₀ : 0 < r := hr.1.2.2
  let F := H.atMode j
  let Z (n : Space3) := (fderiv ℝ X (a,n) ((1,0),0)).2
  let A₀ (n : Space3) := (X (a,n)).1.1
  let B₀ (n : Space3) := (X (a,n)).1.2
  let U : Set Space3 := {n | ContDiffAt ℝ 2 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 2 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 2 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hξ (n : Angle) (m : ℕ) := hGauge.1 a hr.1 n.val (mem_sphere_zero_iff_norm.mp n.property) m
  have hX (n : Angle) (m : ℕ) := P.polarLieCoordinate_smooth_cut hχ hz hr.1 m (fun n => hξ n m) n
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩ 2
  have hCoord (n : Space3) (hn : n ∈ U) : ContDiffAt ℝ 2 (fun y => X (a,y)) n :=
    (show ContDiffAt ℝ 2 X (a,n) from hn).comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hA₀ : ContDiffOn ℝ 2 A₀ U := fun n hn => (hCoord n hn).fst.fst.contDiffWithinAt
  have hB₀ : ContDiffOn ℝ 2 B₀ U := fun n hn => (hCoord n hn).fst.snd.contDiffWithinAt
  have hZ (n : Angle) (i : Axis) : ContinuousAt (fun y => (Z y) i) n.val := by
    have hD := ((hX n 2).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (((1,0),0) : FlatFaceRayPoint)))
    have ht := hD.continuousAt.comp (f := fun y : Space3 => (a,y))
      (continuous_const.prodMk continuous_id).continuousAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp ht.snd
  have hAngular (n : Angle) (i : Axis) :
      ((flatFaceAngularD X (a,n.val) i).1.1 = flatFaceSpherePartial A₀ i n.val) ∧
      ((flatFaceAngularD X (a,n.val) i).1.2 = flatFaceSpherePartial B₀ i n.val) := by
    have hF : HasFDerivAt (fun y : Space3 => (a,y))
        (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hD := (hX n 1).differentiableAt_one.hasFDerivAt.comp n.val hF
    constructor
    · rw [flatFaceAngularD,flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq,
        show fderiv ℝ A₀ n.val = _ from hD.fst.fst.fderiv]
      rfl
    · rw [flatFaceAngularD,flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq,
        show fderiv ℝ B₀ n.val = _ from hD.fst.snd.fderiv]
      rfl
  let k := D.k a
  let d := D.V a/r
  have hPoint (n : Angle) :
      (∑ i : Axis, tangentMix D v.1 a n.val (1,0) i * sphereGradient F n.val i) =
      r^2 * (∑ i : Axis, (Z n.val) i * sphereGradient F n.val i) +
      (-k*d) * (∑ i : Axis, flatFaceSpherePartial A₀ i n.val * sphereGradient F n.val i) +
      (-k) * (∑ i : Axis, flatFaceSpherePartial B₀ i n.val * sphereGradient F n.val i) := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hEntry (i : Axis) : tangentMix D v.1 a n.val (1,0) i =
        r^2*⟪Z n.val,screenAxis n.val i⟫_ℝ -
        k*(d*flatFaceSpherePartial A₀ i n.val + flatFaceSpherePartial B₀ i n.val) := by
      let W := flatFaceScreen n.val (axis i)
      have hW : ⟪n.val,W⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
      have hFrame : polarFrame D.q a n.val 0 W = polarFrame D.q a n.val 0 (axis i) := by
        simp only [polarFrame,hW,zero_smul,sub_zero]
        rfl
      change metricPair (v.1 (radialMap D.q a n.val)) (polarFrame D.q a n.val (1,0) 0)
        (polarFrame D.q a n.val 0 (axis i)) = _
      rw [(hr.2 n).1,← hFrame,flatFaceRimScreenAxis_eq,← (hAngular n i).1,← (hAngular n i).2]
      exact (P.polarLieMetric_radialMixed hχ hz (p := (a,n.val)) hr.1 hn (hξ n 1) hW).2.2
    rw [← flatFaceRimGradient_screen F hn]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hEntry]; ring
  have hAI := flatRicciVectorMoment_integrable H j (m := flatFaceSpherePartial A₀) fun n i =>
    ((flatFaceSpherePartial_smoothOn hU (m := 1) hA₀ i).contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt
  have hBI := flatRicciVectorMoment_integrable H j (m := flatFaceSpherePartial B₀) fun n i =>
    ((flatFaceSpherePartial_smoothOn hU (m := 1) hB₀ i).contDiffAt (hU.mem_nhds (hSphere n.property))).continuousAt
  have hZI := flatRicciVectorMoment_integrable H j (m := fun i n => Z n i) hZ
  have hi := integral_congr_ae (μ := solid) (.of_forall hPoint)
  have hSplit := integral_add ((hZI.const_mul (r^2)).add (hAI.const_mul (-k*d))) (hBI.const_mul (-k))
  have hSplit' := integral_add (hZI.const_mul (r^2)) (hAI.const_mul (-k*d))
  simp only [Pi.add_apply] at hSplit hSplit'
  rw [hSplit,hSplit',
    integral_const_mul,integral_const_mul,integral_const_mul,
    seedSphere_gradient_read hU hSphere H j (hA₀.of_le (by decide)),
    seedSphere_gradient_read hU hSphere H j (hB₀.of_le (by decide))] at hi
  change -(∫ n : Angle, ∑ i : Axis, tangentMix D v.1 a n.val (1,0) i * sphereGradient F n.val i ∂solid) /
    (r^2*angular j) = -fderiv ℝ y a (1,0) + k/r^2*(d*α a + β a)
  rw [hi,seedPolarLie_angularJet H j (fun n => hX n 1) (1,0)]
  change _ = -((∫ n : Angle, ∑ i : Axis, Z n.val i*sphereGradient F n.val i ∂solid)/angular j) +
    k/r^2*(d*readScalar H j A₀ + readScalar H j B₀)
  field_simp [hr₀.ne',show angular j ≠ 0 by linarith]
  ring

end QG.Scalar.Laboratory
