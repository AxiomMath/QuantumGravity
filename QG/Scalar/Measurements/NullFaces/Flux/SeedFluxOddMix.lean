import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOdd
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShift

/-! An angular Lie displacement adds an exact quotient differential
to the normalized odd mixed coefficients on the whole punctured patch. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex oddCurl
  polarFrame movePoints radialMap lie)
open QG.Canonical.Null (polarGauge Diamond tangentMix)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedOddCurl_tangent from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular
open private oddEnergy_projection oddEnergy_partial oddEnergy_projection_fderiv
  from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def seedFluxOdd_mix (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (m : Metric4) (a w : QuotientPoint) : ℝ :=
  ∫ n : Angle, ∑ i, tangentMix D m a n.val w i * oddCurl (H.atMode j) n.val i ∂solid

private def seedFluxOdd_angle (H : Harmonics) (j : ModeIndex)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) :=
  oddEnergy_projection H j (fun q i => (X q).2 i)

private theorem seedFluxOdd_screen (Y : Function3) (n Z : Space3) (hn : ‖n‖ = 1) :
    (∑ i, ⟪Z,flatFaceScreen n (axis i)⟫_ℝ * oddCurl Y n i) =
      ∑ i, Z i * oddCurl Y n i := by
  simp only [flatFaceScreen,inner_sub_right,real_inner_smul_right,axis,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul,sub_mul,
    Finset.sum_sub_distrib]
  simp only [show ∀ i : Axis, n i * ⟪Z,n⟫_ℝ * oddCurl Y n i =
    ⟪Z,n⟫_ℝ * (n i * oddCurl Y n i) from fun i => by ring,
    ← Finset.mul_sum,seedOddCurl_tangent Y hn,mul_zero,sub_zero]

private theorem seedFluxOdd_change {D : Diamond e b z} (H : Harmonics)
    {j : ModeIndex} (hj : j.type = .odd) {m v : Metric4} {a w : QuotientPoint}
    {X : FlatFaceRayPoint → FlatFaceRayPoint} {U : Set Space3} {f : Function3}
    (hU : IsOpen U) (hSphere : sphere (0 : Space3) 1 ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hm : ∀ n : Angle, ∀ i, ContDiffAt ℝ 1 (fun q : FlatFaceRayPoint =>
      tangentMix D m q.1 q.2 w i) (a,n.val))
    (hX : ∀ n : Angle, ContDiffAt ℝ 2 X (a,n.val))
    (hLie : ∀ n : Angle, ∀ i, tangentMix D v a n.val w i =
      tangentMix D m a n.val w i +
      (a.2^2 * ⟪(fderiv ℝ X (a,n.val) (w,0)).2,flatFaceScreen n.val (axis i)⟫_ℝ -
        D.k a * flatFaceSpherePartial f i n.val)) :
    seedFluxOdd_mix D H j v a w = seedFluxOdd_mix D H j m a w +
      a.2^2 * fderiv ℝ (seedFluxOdd_angle H j X) a w := by
  let Y := H.atMode j
  let Z (y : Space3) := (fderiv ℝ X (a,y) (w,0)).2
  let K (q : FlatFaceRayPoint) (i : Axis) := (X q).2 i
  have hK (n : Angle) (i : Axis) : ContDiffAt ℝ 1 (fun q => K q i) (a,n.val) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _
      ((hX n).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).snd
  have hK' (n : Angle) (i : Axis) : oddEnergy_partial K w (a,n.val) i = Z n.val i := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (a,n.val)
      ((hX n).differentiableAt two_ne_zero).hasFDerivAt.snd
    rw [oddEnergy_partial,show fderiv ℝ (fun p => K p i) (a,n.val) = _ from h.fderiv]
    rfl
  let A (n : Angle) := ∑ i, tangentMix D m a n.val w i * oddCurl Y n.val i
  let B (n : Angle) := ∑ i, Z n.val i * oddCurl Y n.val i
  let C (n : Angle) := ∑ i, flatFaceSpherePartial f i n.val * oddCurl Y n.val i
  have hG (n : Angle) (i : Axis) : ContinuousAt (fun y => oddCurl Y y i) n.val :=
    (seedOddCurl_contDiffAt H j i n.val).continuousAt
  have hi : Integrable A solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((hm n i).continuousAt.comp (f := fun y => (a,y))
        (continuous_const.prodMk continuous_id).continuousAt).mul (hG n i)
  have hZ : Integrable B solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n => by
      have h := ((hX n).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((w,0) : FlatFaceRayPoint)))
      have h' := h.continuousAt.comp (f := fun y : Space3 => (a,y))
        (continuous_const.prodMk continuous_id).continuousAt
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp h'.snd).mul (hG n i)
  have hC : Integrable C solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSpherePartial_smoothOn hU (m := 0) hf i).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul (hG n i)
  have hInt : seedFluxOdd_mix D H j v a w =
      ∫ n : Angle, A n + (a.2^2 * B n - D.k a * C n) ∂solid := by
    apply integral_congr_ae
    exact .of_forall fun n => by
      dsimp only [A,B,C]
      rw [← seedFluxOdd_screen Y n.val (Z n.val) (mem_sphere_zero_iff_norm.mp n.property)]
      simp only [hLie,Y,Z,add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.mul_sum]
  have hGrad : (∫ n : Angle, C n ∂solid) = 0 :=
    seedSphere_gradient_oddCurl hU hSphere (H.smooth j.degree j.component 2) hf
  have hd : fderiv ℝ (seedFluxOdd_angle H j X) a w = ∫ n : Angle, B n ∂solid := by
    rw [seedFluxOdd_angle,oddEnergy_projection_fderiv H hj hK]
    exact integral_congr_ae (.of_forall fun n =>
      Finset.sum_congr rfl fun i _ => congrArg (· * oddCurl Y n.val i) (hK' n i))
  rw [hInt,hd]
  erw [integral_add hi ((hZ.const_mul (a.2^2)).sub (hC.const_mul (D.k a))),
    integral_sub (hZ.const_mul (a.2^2)) (hC.const_mul (D.k a))]
  rw [integral_const_mul,integral_const_mul,hGrad,mul_zero,sub_zero]
  rfl

private theorem SeedDiamondRawInputs.signedGreen_oddMix_move
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let m := (A-R).1
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd →
      ∀ a ∈ D.patch, ∀ w : QuotientPoint, w = (1,0) ∨ w = (0,1) →
        seedFluxOdd_mix D H j v.1 a w = seedFluxOdd_mix D H j m a w +
          a.2^2 * fderiv ℝ (seedFluxOdd_angle H j (P.polarLieCoordinate ξ)) a w := by
  intro D J R A hR hA ξ m v hGauge H j hj a ha w hw
  let X := P.polarLieCoordinate ξ
  let U := {n : Space3 | ContDiffAt ℝ 2 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 2 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 2 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hξ (n : Angle) (l : ℕ) := hGauge.1 a ha n.val (mem_sphere_zero_iff_norm.mp n.property) l
  have hX (n : Angle) : ContDiffAt ℝ 2 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 2 (fun n => hξ n 2) n
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  let A₀ (n : Space3) := (X (a,n)).1.1
  let B₀ (n : Space3) := (X (a,n)).1.2
  let d := D.V a / a.2
  let f (n : Space3) := (w.1*d+w.2)*A₀ n + w.1*B₀ n
  have hf : ContDiffOn ℝ 1 f U := by
    intro n hn
    have h := (show ContDiffAt ℝ 2 X (a,n) from hn).comp n
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (((contDiffAt_const.mul h.fst.fst).add
      (contDiffAt_const.mul h.fst.snd)).of_le (by decide)).contDiffWithinAt
  have hpa : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  apply seedFluxOdd_change H hj hU hSphere hf
    (fun n => (P.oddEnergy_smoothRows hχ hz hR hA (a,n.val) hpa 1).1 w) hX
  intro n i
  let W := flatFaceScreen n.val (axis i)
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hW : ⟪n.val,W⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
  have hFrame : polarFrame D.q a n.val 0 W = polarFrame D.q a n.val 0 (axis i) := by
    simp only [polarFrame,hW,zero_smul,sub_zero]
    rfl
  have hF : HasFDerivAt (fun y : Space3 => (a,y))
      (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hD := ((hX n).differentiableAt two_ne_zero).hasFDerivAt.comp n.val hF
  have hdf : flatFaceSpherePartial f i n.val =
      (w.1*d+w.2) * (fderiv ℝ X (a,n.val) (0,W)).1.1 +
        w.1 * (fderiv ℝ X (a,n.val) (0,W)).1.2 := by
    have h := (hD.fst.fst.const_mul (w.1*d+w.2)).add (hD.fst.snd.const_mul w.1)
    rw [flatFaceSpherePartial_apply_screen,flatFaceRimScreenAxis_eq,
      show fderiv ℝ f n.val = _ from h.fderiv]
    rfl
  have hLie : tangentMix D v.1 a n.val w i = tangentMix D m a n.val w i +
      tangentMix D (lie D.g ξ) a n.val w i := by
    simp only [v,m,movePoints,tangentMix,metricPair,Pi.add_apply,Matrix.add_apply,
      add_mul,Finset.sum_add_distrib]
  rw [hLie,hdf]
  apply congrArg (_ + ·)
  unfold tangentMix
  rw [← hFrame]
  have h := (P.polarLieMetric_radialMixed hχ hz (p := (a,n.val)) ha hn (hξ n 1) hW).2
  rcases hw with rfl | rfl
  · simpa only [d,one_mul,add_zero] using h.2
  · simpa only [zero_mul,zero_add,one_mul,add_zero] using h.1

end QG.Scalar.Laboratory
