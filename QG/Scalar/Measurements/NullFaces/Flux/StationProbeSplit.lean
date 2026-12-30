import QG.Scalar.Measurements.NullFaces.Flux.StationProbeEven
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimOrbit
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLocal
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarPrimitive
import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! The even endpoint in tensor and scalar coordinates on the original rim. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Duo ModeIndex Param Seed angular dot2 movePoints polarA tensorT)
open QG.Canonical.Null (completeIn φr φu polarB polarC polarG polarJ rawEven)
open QG.Scalar.Barriers (modes)
open scoped ContDiff Interval Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem probeSplit_firstMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) (Y : ℝ → Duo)
    (hY : ∀ r ∈ Icc 0 P.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) :
    let D := P.realize hχ hz
    let R := D.rim
    seedPolarMomentum D a Y R 0 =
      2 * polarA c a * (R * Y R 0 - ∫ r in (0:ℝ)..R, Y r 0) +
        a * (∫ r in Ioc 0 R, r^2 * φr D r * deriv Y r 1) := by
  intro D R
  let A := polarA c a
  let N := seedPolarMomentum D a Y
  let Q (r : ℝ) := N r 0 - 2*A*r*Y r 0
  let g (r : ℝ) := r^2 * φr D r * deriv Y r 1
  have hR : 0 < R := P.rim_pos
  obtain ⟨_, hN, hN₀, _, hNd⟩ := P.physicalPolarMomentum hχ hz a Y hY
  have hYc : ContinuousOn (fun r => Y r 0) (Icc 0 R) := fun r hr =>
    ((contDiffAt_pi.mp (hY r hr 1)) 0).continuousAt.continuousWithinAt
  have hNc : ContinuousOn (fun r => N r 0) (Icc 0 R) := fun r hr =>
    ((contDiffAt_pi.mp (hN r hr 1)) 0).continuousAt.continuousWithinAt
  have hQ : ContinuousOn Q (Icc 0 R) :=
    hNc.sub ((continuousOn_const.mul continuousOn_id).mul hYc)
  obtain ⟨_, hφ⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hφr : ContinuousOn (φr D) (Icc 0 R) := by
    intro r hr
    have hNear := (P.open_u.prod P.open_s).mem_nhds
      (show (0,r) ∈ P.U ×ˢ P.S from ⟨P.zero_u,P.arc hr⟩)
    exact ((hφ.contDiffAt hNear).continuousAt.comp
      (f := fun s : ℝ => ((0:ℝ),s))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hYd : ContinuousOn (fun r => deriv Y r 1) (Icc 0 R) := fun r hr =>
    ((contDiffAt_pi.mp ((hY r hr 2).derivWithin (m := 0) (by simp))) 1).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc 0 R) :=
    ((continuousOn_id.pow 2).mul hφr).mul hYd
  have hDer (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt Q (a * g r - 2*A * Y r 0) r := by
    have hMomentum : HasDerivAt (fun s => N s 0) (2*A*r*deriv Y r 0 + a*g r) r := by
      apply ((hasDerivAt_pi.mp (hNd r (Ioo_subset_Ioc_self hr))) 0).congr_deriv
      simp [polarB, polarC, polarG, polarJ, g, A]
      ring
    have hTrace := (hasDerivAt_pi.mp ((hY r (Ioo_subset_Icc_self hr) 1).differentiableAt_one.hasDerivAt)) 0
    apply (hMomentum.sub (((hasDerivAt_id' r).const_mul (2*A)).fun_mul hTrace)).congr_deriv
    ring
  have hIg : IntervalIntegrable (fun r => a * g r) volume 0 R :=
    (continuousOn_const.mul hg).intervalIntegrable_of_Icc hR.le
  have hIY : IntervalIntegrable (fun r => 2*A * Y r 0) volume 0 R :=
    (continuousOn_const.mul hYc).intervalIntegrable_of_Icc hR.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hQ hDer (hIg.sub hIY)
  rw [intervalIntegral.integral_sub hIg hIY, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR.le] at hFTC
  change _ = N R 0 - 2*A*R*Y R 0 - (N 0 0 - 2*A*0*Y 0 0) at hFTC
  have hZero : N 0 = 0 := hN₀
  rw [hZero] at hFTC
  simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero] at hFTC
  change N R 0 = 2*A*(R*Y R 0 - ∫ r in (0:ℝ)..R, Y r 0) + a*(∫ r in Ioc 0 R, g r)
  linear_combination -hFTC

theorem SeedDiamondRawInputs.stationProbeSplit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source}, completeIn D Ju →
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ (U : SeedMasterMove P hχ hz (Au-Ru)) (V : SeedMasterMove P hχ hz (Av-Rv)),
        let u := movePoints D.g D.field (Au-Ru) U.ξ
        let v := movePoints D.g D.field (Av-Rv) V.ξ
        ∀ j : ModeIndex,
          let R := D.rim
          let X := P.polarLieCoordinate U.ξ
          let α := seedPolarLieAlpha modes j X (0,R)
          let β := seedPolarLieBeta modes j X (0,R)
          let Y := seedTraceRawEven P V.K V.E modes j
          let Z := rawEven D modes v j R
          let N := seedProjectedMomentum D modes j v R
          stationProbeEven D v X j =
            rawEven D modes u j R 0 * tensorT (fun r => rawEven D modes v j r 0) R +
            α * (N 1 - R*φu D R*Z 1) +
            β * (2/R * (∫ r in Ioc 0 R, r^2 * φr D r * deriv Y r 1) - R*φr D R*Z 1) := by
  intro D Ju Ru Au Jv Rv Av hJu hRu hAu hRv hAv U V u v j R X α β Y Z N
  let a := angular j
  let A := polarA c a
  let y := seedPolarLieY modes j X (0,R)
  have hR : 0 < R := P.rim_pos
  have hRim : R ∈ Ioc 0 D.rim := ⟨hR, le_rfl⟩
  have hRimC : R ∈ Icc 0 D.rim := Ioc_subset_Icc_self hRim
  have hY (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m Y r :=
    P.traceRawEven_smoothAt V.metricSmooth V.onCut modes j hr m
  have hAgree (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : Y =ᶠ[𝓝 r] rawEven D modes v j :=
    P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar modes j hr
  have hReads : rawEven D modes u j R = (polarB D a R).mulVec ![y,α] ∧
      β = a * R * y / 2 ∧ N = seedPolarMomentum D a Y R := by
    rcases lt_or_ge j.degree 2 with hLow | hHigh
    · exact ⟨P.signedGreen_lowRimRaw hχ hz hJu hRu hAu U.gauge U.bondi modes j hLow,
        (P.signedGreen_lowRimProjectedGauge hχ hz hJu hRu hAu U.gauge U.bondi modes j).self_of_nhds.2.2.2,
        P.signedGreen_lowMomentum_eq_primitive hχ hz hRv hAv V.gauge V.bondi modes j hLow
          hY hAgree hRim⟩
    · have ha : 2 < a := by linarith [highEnergy_a j hHigh]
      have hPrimitive := P.signedGreen_projectedMomentum_eq_primitive hχ hz
        hRv hAv V.gauge V.bondi modes j ha hY hAgree hRimC
      have hExt := seedPolarMomentum_eqOn D a (fun r hr => (hAgree r hr).deriv_eq) hRimC
      exact ⟨(P.signedGreen_rimOrbit_explicit hχ hz hJu hRu hAu U.gauge U.bondi modes j ha).1,
        (P.signedGreen_rimProjectedGauge hχ hz hJu hRu hAu U.gauge U.bondi modes j ha).self_of_nhds.2.2.2,
        hPrimitive.trans hExt.symm⟩
  obtain ⟨hRaw, hBeta, hN⟩ := hReads
  have hTensorCoeff : rawEven D modes u j R 0 = A * R * y := by
    rw [hRaw]
    simpa [polarB, polarC, polarG, A] using mul_comm y (polarA c a * R)
  have hEnd : Y R = Z := (hAgree R hRim).eq_of_nhds
  have hIntegral : (∫ r in (0:ℝ)..R, rawEven D modes v j r 0) =
      ∫ r in (0:ℝ)..R, Y r 0 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro r hr
    exact congrFun (hAgree r (Ioo_subset_Ioc_self hr)).eq_of_nhds.symm 0
  have hFirst : N 0 =
      2*A*(R*Z 0 - ∫ r in (0:ℝ)..R, Y r 0) +
        a*(∫ r in Ioc 0 R, r^2 * φr D r * deriv Y r 1) := by
    rw [hN, ← hEnd]
    exact probeSplit_firstMomentum P hχ hz a Y hY
  have hEndpoint : stationProbeEven D v X j =
      y * (N 0 - (A*R*Z 0 + a*R^2*φr D R/2*Z 1)) +
      α * (N 1 - R*φu D R*Z 1) := by
    change dot2 ![y,α] (N - (polarB D a R).transpose.mulVec Z) = _
    simp [dot2, polarB, polarC, polarG, Fin.sum_univ_two, A]
  rw [hEndpoint, hTensorCoeff, hBeta, hFirst, tensorT, hIntegral]
  field_simp [hR.ne']
  ring

end QG.Scalar.Laboratory
