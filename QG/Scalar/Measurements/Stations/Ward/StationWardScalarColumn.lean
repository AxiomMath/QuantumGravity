import QG.Scalar.Measurements.Stations.Cells.StationColumnEntry
import QG.Scalar.Measurements.Stations.Waves.StationWaveAdvancedFlux
import QG.Scalar.Measurements.Stations.Rays.StationCapCanonicalCuts

/-! Ordinary scalar waves and their forms as one-component polar columns. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.Scalar.Laboratory
open scoped ContDiff Interval Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

private theorem stationWardScalar_fderiv {Y : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hY : DifferentiableAt ℝ Y p) :
    fderiv ℝ (fun (q : ℝ × ℝ) (_ : Unit) => Y q) p v = fun _ : Unit => fderiv ℝ Y p v := by
  rw [fderiv_pi (fun _ : Unit => hY)]
  rfl

theorem stationWardScalarColumn {V Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hY : ContDiffAt ℝ 2 Y p) (h : stationWaveResidual V Y p = 0) :
    stationPolarOperator (fun _ => (0 : Matrix Unit Unit ℝ))
      (fun q _ _ => V q) (fun q _ => Y q) p = 0 := by
  let U : ℝ × ℝ → Unit → ℝ := fun q _ => Y q
  have hNear : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ Y q :=
    (hY.eventually (by decide)).mono fun _ hq => hq.differentiableAt (by decide)
  have hSecond (v : ℝ × ℝ) (slice : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
      (hSlice : ∀ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ},
        DifferentiableAt ℝ f q → slice f q = fderiv ℝ f q v) :
      fderiv ℝ (fun q => fderiv ℝ U q v) p v = fun _ : Unit => slice (slice Y) p := by
    let J (q : ℝ × ℝ) := fderiv ℝ Y q v
    have hJ : DifferentiableAt ℝ J p :=
      ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
    have hA : slice Y =ᶠ[𝓝 p] J := hNear.mono fun _ hq => hSlice hq
    have hCol : (fun q => fderiv ℝ U q v) =ᶠ[𝓝 p] fun q _ => J q :=
      hNear.mono fun _ hq => stationWardScalar_fderiv hq
    have hB := hSlice (hJ.congr_of_eventuallyEq hA)
    rw [hA.fderiv_eq (𝕜 := ℝ)] at hB
    rw [hCol.fderiv_eq (𝕜 := ℝ), stationWardScalar_fderiv hJ, hB]
  have hTime := hSecond (1,0) angularSliceDeriv (fun hq => angularSliceDeriv_eq hq)
  have hRadial := hSecond (0,1) radialSliceDeriv (fun hq => radialSliceDeriv_eq hq)
  change stationPolarOperator (fun _ => (0 : Matrix Unit Unit ℝ)) (fun q _ _ => V q) U p = 0
  funext i
  unfold stationPolarOperator facePolarWaveAt
  dsimp only
  rw [hTime, hRadial]
  simpa only [Matrix.zero_mulVec, smul_zero, add_zero, Matrix.mulVec, dotProduct,
    Fintype.sum_unique, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, U, stationWaveResidual] using h

theorem stationWardScalarForm {R : ℝ} (hR : 0 < R) {Y T : ℝ × ℝ → ℝ}
    (hy : ∀ r ∈ Ioo 0 R, ContDiffAt ℝ 1 Y (0,r))
    (ht : ∀ r ∈ Ioo 0 R, ContDiffAt ℝ 1 T (0,r)) :
    let U : ℝ × ℝ → Unit → ℝ := fun q _ => Y q
    let Z : ℝ × ℝ → Unit → ℝ := fun q _ => T q
    stationWaveAdvancedForm 0 R Y T =
      ∫ r in (0:ℝ)..R, Z (0,r) ⬝ᵥ facePolarMomentum 0 (U (0,r)) (fderiv ℝ U (0,r) (1,0)) -
        facePolarMomentum 0 (Z (0,r)) (fderiv ℝ Z (0,r) (1,0)) ⬝ᵥ U (0,r) := by
  dsimp only
  rw [stationWaveAdvancedForm, sub_zero]
  apply intervalIntegral.integral_congr_Ioo_of_le hR.le
  intro r hr
  have hVelocity {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (0,r)) :
      fderiv ℝ (fun (q : ℝ × ℝ) (_ : Unit) => F q) (0,r) (1,0) =
        fun _ : Unit => stationWaveTime F 1 (0,r) := by
    refine (stationWardScalar_fderiv hF).trans (funext fun _ => ?_)
    simpa only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv]
      using (angularSliceDeriv_eq hF).symm
  simp only [facePolarMomentum, Matrix.zero_mulVec, sub_zero, dotProduct, Fintype.sum_unique,
    hVelocity (hy r hr).differentiableAt_one, hVelocity (ht r hr).differentiableAt_one]

end QG.Scalar.Measurements.Stations
