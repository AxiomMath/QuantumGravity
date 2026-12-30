import QG.Scalar.Measurements.Stations.Optics.StationLaunchCurlDefs
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddGauge
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf

/-! The unnormalized mixed curl kills every smooth Lie variation on the seed patch. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular
  crossMatrix oddCurl lie polarFrame radialMap)
open QG.Canonical.Null (Diamond tangentMix)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedOddCurl_apply from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular
open private crossMatrix_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private seedFluxOdd_screen from QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddMix
open private seedTrace_integral_smoothAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private stationProbe_mixedPartials from QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf
open private flatFace_integrableSphere_of_continuousAt flatFaceSpherePartial_smoothOn
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatFaceRimScreenAxis_eq from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimLieTrace
open private flatFaceSpherePartial_apply_screen from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceRimAngularLie
open private flatFaceScreen_normal from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem launchOddCurl_smooth {Y : Function3} (hY : ContDiff ℝ ∞ Y) (i : Axis) :
    ContDiff ℝ 2 (fun n => oddCurl Y n i) := by
  simp only [seedOddCurl_apply]
  exact ContDiff.sum fun k _ => ((crossMatrix_smooth i k).of_le (by norm_num)).neg.mul
    ((hY.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const)

private def launchPolarIntegrand (Y : Function3) (X : FlatFaceRayPoint → FlatFaceRayPoint)
    (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, (X p).2 i * oddCurl Y p.2 i

private theorem launchPolarIntegrand_smooth {Y : Function3} {X : FlatFaceRayPoint → FlatFaceRayPoint}
    {p : FlatFaceRayPoint} (hY : ContDiff ℝ ∞ Y) (hX : ContDiffAt ℝ 2 X p) :
    ContDiffAt ℝ 2 (launchPolarIntegrand Y X) p :=
  ContDiffAt.sum fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp p hX.snd).mul
      ((launchOddCurl_smooth hY i).contDiffAt.comp p contDiffAt_snd)

private theorem launchPolarIntegrand_fderiv {Y : Function3} {X : FlatFaceRayPoint → FlatFaceRayPoint}
    {p : FlatFaceRayPoint} (hY : ContDiff ℝ ∞ Y) (hX : ContDiffAt ℝ 2 X p) (w : QuotientPoint) :
    fderiv ℝ (launchPolarIntegrand Y X) p (w,0) =
      ∑ i : Axis, (fderiv ℝ X p (w,0)).2 i * oddCurl Y p.2 i := by
  let A (i : Axis) (q : FlatFaceRayPoint) := (X q).2 i
  let W (i : Axis) (q : FlatFaceRayPoint) := oddCurl Y q.2 i
  have hA (i : Axis) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
    (hX.differentiableAt two_ne_zero).hasFDerivAt.snd
  have hW (i : Axis) := ((launchOddCurl_smooth hY i).differentiable two_ne_zero p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd : HasFDerivAt Prod.snd _ p)
  have hDW (i : Axis) : fderiv ℝ (W i) p (w,0) = 0 := by
    rw [show fderiv ℝ (W i) p = _ from (hW i).fderiv]
    change fderiv ℝ (fun n => oddCurl Y n i) p.2 0 = 0
    exact map_zero _
  have hDA (i : Axis) : fderiv ℝ (A i) p (w,0) = (fderiv ℝ X p (w,0)).2 i := by
    rw [show fderiv ℝ (A i) p = _ from (hA i).fderiv]
    rfl
  have hAd (i : Axis) : DifferentiableAt ℝ (A i) p := (hA i).differentiableAt
  have hWd (i : Axis) : DifferentiableAt ℝ (W i) p := (hW i).differentiableAt
  change fderiv ℝ (fun q => ∑ i, A i q * W i q) p (w,0) = _
  rw [fderiv_fun_sum (fun i _ => (hAd i).fun_mul (hWd i)),
    _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul (hAd i) (hWd i),
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hDW i, hDA i, smul_zero, zero_add,
    smul_eq_mul]
  exact mul_comm _ _

private theorem launchMix_lie_eq (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {Y : Function3} (hY : ContDiff ℝ ∞ Y)
    {ξ : Four → Four} (hξ : ContDiff ℝ ∞ ξ) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    ∀ a ∈ D.patch, ∀ w : QuotientPoint, w = (1,0) ∨ w = (0,1) →
      stationLaunchMix D Y (lie D.g ξ) w a =
        fderiv ℝ (fun q => ∫ n : Angle, launchPolarIntegrand Y X (q,n.val) ∂solid) a w := by
  intro D X a ha w hw
  have hξAt (p : Four) : ContDiffAt ℝ 2 ξ p :=
    (hξ.of_le (by simp)).contDiffAt
  have hX (n : Angle) : ContDiffAt ℝ 2 X (a,n.val) :=
    P.polarLieCoordinate_smooth_cut hχ hz ha 2 (fun n => hξAt _) n
  let U := {n : Space3 | ContDiffAt ℝ 2 X (a,n)}
  have hU : IsOpen U := by
    have h : IsOpen {p : FlatFaceRayPoint | ContDiffAt ℝ 2 X p} :=
      isOpen_iff_mem_nhds.mpr fun p hp => (show ContDiffAt ℝ 2 X p from hp).eventually (by simp)
    exact h.preimage (continuous_const.prodMk continuous_id)
  have hSphere : sphere (0 : Space3) 1 ⊆ U := fun n hn => hX ⟨n,hn⟩
  let d := D.V a / a.2
  let f (n : Space3) := (w.1*d+w.2)*(X (a,n)).1.1 + w.1*(X (a,n)).1.2
  have hf : ContDiffOn ℝ 1 f U := by
    intro n hn
    have h := (show ContDiffAt ℝ 2 X (a,n) from hn).comp n
      (contDiffAt_const.prodMk contDiffAt_id)
    exact (((contDiffAt_const.mul h.fst.fst).add
      (contDiffAt_const.mul h.fst.snd)).of_le (by decide)).contDiffWithinAt
  let Z (n : Space3) := (fderiv ℝ X (a,n) (w,0)).2
  have hLie (n : Angle) (i : Axis) :
      tangentMix D (lie D.g ξ) a n.val w i =
        a.2^2 * ⟪Z n.val,flatFaceScreen n.val (axis i)⟫_ℝ -
          D.k a * flatFaceSpherePartial f i n.val := by
    let W := flatFaceScreen n.val (axis i)
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hW : ⟪n.val,W⟫_ℝ = 0 := flatFaceScreen_normal _ hn _
    have hFrame : polarFrame D.q a n.val 0 W = polarFrame D.q a n.val 0 (axis i) := by
      simp only [polarFrame, hW, zero_smul, sub_zero]
      rfl
    have hF : HasFDerivAt (fun y : Space3 => (a,y))
        (ContinuousLinearMap.inr ℝ QuotientPoint Space3) n.val :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hD := ((hX n).differentiableAt two_ne_zero).hasFDerivAt.comp n.val hF
    have hdf : flatFaceSpherePartial f i n.val =
        (w.1*d+w.2)*(fderiv ℝ X (a,n.val) (0,W)).1.1 +
          w.1*(fderiv ℝ X (a,n.val) (0,W)).1.2 := by
      have h := (hD.fst.fst.const_mul (w.1*d+w.2)).add (hD.fst.snd.const_mul w.1)
      rw [flatFaceSpherePartial_apply_screen, flatFaceRimScreenAxis_eq,
        show fderiv ℝ f n.val = _ from h.fderiv]
      rfl
    unfold tangentMix
    rw [← hFrame, hdf]
    have h := (P.polarLieMetric_radialMixed hχ hz (p := (a,n.val)) ha hn
      ((hξAt _).of_le (by decide)) hW).2
    rcases hw with rfl | rfl
    · simpa only [d, Z, one_mul, add_zero] using h.2
    · simpa only [Z, zero_mul, zero_add, one_mul, add_zero] using h.1
  let B (n : Angle) := ∑ i, Z n.val i * oddCurl Y n.val i
  let C (n : Angle) := ∑ i, flatFaceSpherePartial f i n.val * oddCurl Y n.val i
  have hB : Integrable B solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n => by
      have h := ((hX n).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := ((w,0) : FlatFaceRayPoint)))
      have h' := h.continuousAt.comp (f := fun y : Space3 => (a,y))
        (continuous_const.prodMk continuous_id).continuousAt
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp h'.snd).mul
        (launchOddCurl_smooth hY i).continuous.continuousAt
  have hC : Integrable C solid := integrable_finsetSum _ fun i _ =>
    flatFace_integrableSphere_of_continuousAt fun n =>
      (((flatFaceSpherePartial_smoothOn hU (m := 0) hf i).contDiffAt
        (hU.mem_nhds (hSphere n.property))).continuousAt).mul
          (launchOddCurl_smooth hY i).continuous.continuousAt
  have hInt : (∫ n : Angle, ∑ i, tangentMix D (lie D.g ξ) a n.val w i * oddCurl Y n.val i ∂solid) =
      ∫ n : Angle, a.2^2 * B n - D.k a * C n ∂solid := by
    apply integral_congr_ae
    exact .of_forall fun n => by
      dsimp only [B,C]
      rw [← seedFluxOdd_screen Y n.val (Z n.val) (mem_sphere_zero_iff_norm.mp n.property)]
      simp only [hLie, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hGrad : (∫ n : Angle, C n ∂solid) = 0 :=
    seedSphere_gradient_oddCurl hU hSphere (hY.of_le (by simp)) hf
  have hDeriv : fderiv ℝ (fun q => ∫ n : Angle, launchPolarIntegrand Y X (q,n.val) ∂solid) a w =
      ∫ n : Angle, B n ∂solid := by
    rw [seedPolarLie_integral_fderiv (fun n =>
      (launchPolarIntegrand_smooth hY (hX n)).of_le (by norm_num))]
    exact integral_congr_ae (.of_forall fun n => launchPolarIntegrand_fderiv hY (hX n) w)
  unfold stationLaunchMix
  rw [hInt, integral_sub (hB.const_mul (a.2^2)) (hC.const_mul (D.k a)),
    integral_const_mul, integral_const_mul, hGrad, mul_zero, sub_zero, hDeriv]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (D.chart.2.2.2 a ha).2.1.ne')

/-- The angular projection of a Lie variation is an exact quotient
differential, so its mixed curl vanishes on the patch. -/
theorem stationLaunchCurl_lie (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ Y : Function3, ContDiff ℝ ∞ Y → ∀ X : Four → Four, ContDiff ℝ ∞ X →
    ∀ a ∈ D.patch, stationLaunchCurl D Y (lie D.g X) a = 0 := by
  intro D Y hY ξ hξ a ha
  let E := launchPolarIntegrand Y (P.polarLieCoordinate ξ)
  let F (q : QuotientPoint) := ∫ n : Angle, E (q,n.val) ∂solid
  have hF : ContDiffAt ℝ 2 F a :=
    seedTrace_integral_smoothAt 2 fun n =>
      launchPolarIntegrand_smooth hY
        (P.polarLieCoordinate_smooth_cut hχ hz ha 2
          (fun n => (hξ.of_le (by simp)).contDiffAt) n)
  obtain ⟨d, hr, hu⟩ := stationProbe_mixedPartials hF
  have hRadial : HasDerivAt (fun r => stationLaunchMix D Y (lie D.g ξ) (1,0) (a.1,r)) d a.2 := by
    apply hr.congr_of_eventuallyEq
    have hNear : ∀ᶠ r in 𝓝 a.2, (a.1,r) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt (D.chart.1.mem_nhds ha)
    exact hNear.mono fun r hp => launchMix_lie_eq P hχ hz hY hξ (a.1,r) hp _ (.inl rfl)
  have hTime : HasDerivAt (fun u => stationLaunchMix D Y (lie D.g ξ) (0,1) (u,a.2)) d a.1 := by
    apply hu.congr_of_eventuallyEq
    have hNear : ∀ᶠ u in 𝓝 a.1, (u,a.2) ∈ D.patch :=
      (continuous_id.prodMk continuous_const).continuousAt (D.chart.1.mem_nhds ha)
    exact hNear.mono fun u hp => launchMix_lie_eq P hχ hz hY hξ (u,a.2) hp _ (.inr rfl)
  simp only [stationLaunchCurl, hRadial.deriv, hTime.deriv, sub_self]

/-- Specializing the angular test to an odd harmonic recovers the
normalized probe curl with its original radial and angular factors. -/
theorem stationLaunchCurl_odd (D : Diamond e b z) (H : Harmonics) (m : ModeIndex)
    (hm : m.type = .odd) (h : Metric4) (a : QuotientPoint) :
    Real.sqrt (angular m * (angular m-2)) * stationProbeCurl D H m h a =
      a.2^3 / Real.sqrt (c.gamma*c.hbar) * stationLaunchCurl D (H.atMode m) h a / D.k a := by
  have hDegree : (2 : ℝ) ≤ m.degree := by
    exact_mod_cast m.high (by simp [hm])
  have hAngSub : 0 < angular m - 2 := by
    unfold angular
    nlinarith [sq_nonneg ((m.degree : ℝ) - 2)]
  have hAng : 0 < angular m := by linarith
  have hFactor : Real.sqrt (angular m * (angular m - 2)) *
      Real.sqrt (angular m / (angular m - 2)) = angular m := by
    rw [← Real.sqrt_mul (mul_nonneg hAng.le hAngSub.le), show
      (angular m * (angular m - 2)) * (angular m / (angular m - 2)) = angular m * angular m by
        field_simp [hAngSub.ne']]
    exact Real.sqrt_mul_self hAng.le
  have hMix (v q : QuotientPoint) : stationProbeMixed D H m h v q =
      stationLaunchMix D (H.atMode m) h v q / angular m := by
    simp only [stationProbeMixed, stationLaunchMix, div_div]
  calc
    _ = (Real.sqrt (angular m * (angular m-2)) *
          Real.sqrt (angular m / (angular m-2)) / angular m) *
        (a.2^3 / Real.sqrt (c.gamma*c.hbar) * stationLaunchCurl D (H.atMode m) h a / D.k a) := by
      simp only [stationProbeCurl, hMix, deriv_div_const, stationLaunchCurl]
      ring
    _ = _ := by rw [hFactor, div_self hAng.ne', one_mul]

end QG.Scalar.Measurements.Stations
