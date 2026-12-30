import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieCoefficients
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieGradient

/-! Residual gauge transport and area reset in the canonical harmonics. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap Harmonics ModeIndex
  angular readScalar sphereGradient)
open QG.Canonical.Null (Bondi completeIn polarGauge)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private flatFaceRimScreen_trace flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceRimGradient_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieGradient

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedPolarLie_divergence {X : FlatFaceRayPoint → FlatFaceRayPoint}
    {a : QuotientPoint} {n : Space3} (hn : ‖n‖ = 1)
    (hX : DifferentiableAt ℝ X (a,n)) (hT : ⟪n,(X (a,n)).2⟫_ℝ = 0) :
    flatFaceRayDivergence (fun q => (X q).2) (a,n) =
      flatFaceSphereDiv (fun i y => (X (a,y)).2 i) n := by
  let J (y : Space3) : Four := (0,(X (a,y)).2)
  have hF : HasFDerivAt (fun y : Space3 => (a,y))
      (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hZ := hX.hasFDerivAt.snd.comp n hF
  have hJ : HasFDerivAt J _ n := (hasFDerivAt_const (0 : ℝ) n).prodMk hZ
  have hD (i : Axis) : flatFaceAngularD (fun q => (X q).2) (a,n) i =
      (fderiv ℝ J n (screenAxis n i)).2 := by
    rw [flatFaceAngularD, hJ.fderiv,hX.hasFDerivAt.snd.fderiv,
      flatFaceRimScreenAxis_eq]
    rfl
  have hN : (∑ i : Axis, n i * (J n).2 i) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at hT
    simpa only [star_trivial,mul_comm] using hT
  simp only [flatFaceRayDivergence,hD,← flatFaceRimScreenAxis_eq,flatFaceSphereDiv]
  change _ = (∑ i : Axis, flatFaceSpherePartial (fun y => (J y).2 i) i n) -
    2*(∑ i : Axis, n i*(J n).2 i)
  rw [hN,mul_zero,sub_zero]
  simpa only [← real_inner_comm (screenAxis n _)] using flatFaceRimScreen_trace hJ.differentiableAt hn

theorem SeedDiamondRawInputs.signedGreen_rimProjectedGauge
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := ScalarModel.Null.movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      let X := P.polarLieCoordinate ξ
      let α := seedPolarLieAlpha H j X
      let β := seedPolarLieBeta H j X
      let y := seedPolarLieY H j X
      ∀ᶠ a in 𝓝 (0,D.rim), a ∈ D.patch ∧
        fderiv ℝ α a (0,1) = 0 ∧ fderiv ℝ y a (0,1) = D.k a/a.2^2*α a ∧
        β a = angular j*a.2*y a/2 := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj X α β y
  filter_upwards [P.signedGreen_rimGauge hχ hz hJ hR hA hGauge hBondi] with a ha
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz ha.1 1 (fun n =>
    hGauge.1 a ha.1 n.val (mem_sphere_zero_iff_norm.mp n.property) 1) n
  let U : Set Space3 := {n | ContDiffAt ℝ 1 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 1 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 1 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  have hCoord (n : Space3) (hn : n ∈ U) : ContDiffAt ℝ 1 (fun y => X (a,y)) n :=
    (show ContDiffAt ℝ 1 X (a,n) from hn).comp n (contDiffAt_const.prodMk contDiffAt_id)
  have hZ (i : Axis) : ContDiffOn ℝ 1 (fun n => (X (a,n)).2 i) U := fun n hn =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp n
      (hCoord n hn).snd).contDiffWithinAt
  have hα : ContDiffOn ℝ 1 (fun n => (X (a,n)).1.1) U := fun n hn =>
    (hCoord n hn).fst.fst.contDiffWithinAt
  have hαPart (n : Angle) (i : Axis) : (flatFaceAngularD X (a,n.val) i).1.1 =
      flatFaceSpherePartial (fun y => (X (a,y)).1.1) i n.val := by
    rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq,flatFaceAngularD]
    have hF : HasFDerivAt (fun y : Space3 => (a,y))
        (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := (hX n).differentiableAt_one.hasFDerivAt.fst.fst.comp n.val hF
    rw [show fderiv ℝ (fun y => (X (a,y)).1.1) n.val = _ from h.fderiv]
    rfl
  have hr : 0 < a.2 := ha.1.2.2
  have hj₀ : angular j ≠ 0 := by linarith
  refine ⟨ha.1,?_,?_,?_⟩
  · rw [(seedPolarLie_scalarJets H j hX (0,1)).1]
    have h (n : Angle) : (fderiv ℝ X (a,n.val) ((0,1),0)).1.1 = 0 := (ha.2 n).1
    unfold readScalar
    change (∫ n : Angle, (fderiv ℝ X (a,n.val) ((0,1),0)).1.1 * H.atMode j n.val ∂solid) = 0
    simp only [h,zero_mul,integral_zero]
  · rw [seedPolarLie_angularJet H j hX (0,1)]
    let Z (n : Angle) := (fderiv ℝ X (a,n.val) ((0,1),0)).2
    let G := sphereGradient (H.atMode j)
    have hpoint (n : Angle) : a.2^2 * (∑ i : Axis, Z n i * G n.val i) =
        D.k a * ∑ i : Axis, flatFaceSpherePartial (fun y => (X (a,y)).1.1) i n.val * G n.val i := by
      rw [← flatFaceRimGradient_screen _ (mem_sphere_zero_iff_norm.mp n.property)]
      simp only [Finset.mul_sum,flatFaceRimScreenAxis_eq]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← mul_assoc,show a.2^2*⟪Z n,flatFaceScreen n.val (axis i)⟫_ℝ = _ from (ha.2 n).2.1 i,
          hαPart, mul_assoc]
    have hi := integral_congr_ae (μ := solid) (.of_forall hpoint)
    rw [integral_const_mul,integral_const_mul,seedSphere_gradient_read hU hSphere H j hα] at hi
    change ((∫ n : Angle, ∑ i : Axis, Z n i * G n.val i ∂solid) / angular j) =
      D.k a/a.2^2 * readScalar H j (fun y => (X (a,y)).1.1)
    field_simp [hj₀,hr.ne']
    linarith only [hi]
  · have hpoint (n : Angle) : 2*(X (a,n.val)).1.2 =
        -a.2*flatFaceSphereDiv (fun i y => (X (a,y)).2 i) n.val := by
      have hn := mem_sphere_zero_iff_norm.mp n.property
      have hT : ⟪n.val,(X (a,n.val)).2⟫_ℝ = 0 := by
        have h := P.polarLieCoordinate_tangent ⟨ha.1.1,ha.1.2.1⟩ hr
          (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) ξ
        rw [show seedBondiUnit n.val = n.val by simp [seedBondiUnit,hn]] at h
        exact h
      rw [← seedPolarLie_divergence hn (hX n).differentiableAt_one hT]
      exact (ha.2 n).2.2
    have hi := flatFaceSphereDiv_radius_read hU hSphere H j hZ (r := a.2)
      (β := fun n => (X (a,n)).1.2) hpoint
    have hI (n : Angle) : (∑ i : Axis, sphereGradient (H.atMode j) n.val i * (X (a,n.val)).2 i) =
        seedPolarLieAngularRead H j (fun p => (X p).2) (a,n.val) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [hI] at hi
    change readScalar H j (fun n => (X (a,n)).1.2) = angular j*a.2 *
      ((∫ n : Angle, seedPolarLieAngularRead H j (fun p => (X p).2) (a,n.val) ∂solid) / angular j) / 2
    field_simp [hj₀]
    linarith only [hi]

end QG.Scalar.Laboratory
