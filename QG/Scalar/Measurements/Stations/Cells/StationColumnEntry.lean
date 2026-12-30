import QG.Scalar.Measurements.Stations.Rays.StationPolarSwitch
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Entrywise form of the polar wave operator. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem columnFDeriv_apply {Y : ℝ × ℝ → Fin 2 → ℝ} {p : ℝ × ℝ}
    (hY : DifferentiableAt ℝ Y p) (i : Fin 2) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => Y z i) p v = fderiv ℝ Y p v i := by
  let E : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D v)
    (E.hasFDerivAt.comp p hY.hasFDerivAt).fderiv

theorem stationColumnEntry (A V : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {Y : ℝ × ℝ → Fin 2 → ℝ} {p : ℝ × ℝ} (hY : ContDiffAt ℝ 2 Y p) (i : Fin 2) :
    stationPolarOperator A V Y p i =
      stationWaveResidual 0 (fun z => Y z i) p +
        ∑ j, (2 * (A p i j * (fderiv ℝ (fun z => Y z j) p (0,1) -
          fderiv ℝ (fun z => Y z j) p (1,0))) + V p i j * Y p j) := by
  have hNear : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ Y z :=
    (hY.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)
  have hTime : angularSliceDeriv (fun z => Y z i) =ᶠ[𝓝 p] fun z => fderiv ℝ Y z (1,0) i :=
    hNear.mono fun _ h =>
      (angularSliceDeriv_eq (differentiableAt_pi.mp h i)).trans (columnFDeriv_apply h i (1,0))
  have hRadial : radialSliceDeriv (fun z => Y z i) =ᶠ[𝓝 p] fun z => fderiv ℝ Y z (0,1) i :=
    hNear.mono fun _ h =>
      (radialSliceDeriv_eq (differentiableAt_pi.mp h i)).trans (columnFDeriv_apply h i (0,1))
  have hDiff (v : ℝ × ℝ) : DifferentiableAt ℝ (fun z => fderiv ℝ Y z v) p :=
    ((hY.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt_one
  have hTT : angularSliceDeriv (angularSliceDeriv (fun z => Y z i)) p =
      fderiv ℝ (fun z => fderiv ℝ Y z (1,0)) p (1,0) i := by
    rw [angularSliceDeriv_eq ((differentiableAt_pi.mp (hDiff (1,0)) i).congr_of_eventuallyEq hTime),
      hTime.fderiv_eq (𝕜 := ℝ)]
    exact columnFDeriv_apply (hDiff _) i _
  have hXX : radialSliceDeriv (radialSliceDeriv (fun z => Y z i)) p =
      fderiv ℝ (fun z => fderiv ℝ Y z (0,1)) p (0,1) i := by
    rw [radialSliceDeriv_eq ((differentiableAt_pi.mp (hDiff (0,1)) i).congr_of_eventuallyEq hRadial),
      hRadial.fderiv_eq (𝕜 := ℝ)]
    exact columnFDeriv_apply (hDiff _) i _
  simp only [stationPolarOperator,QG.Scalar.Laboratory.facePolarWaveAt,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,Matrix.mulVec_apply_eq_sum,stationWaveResidual,hTT,hXX,
    Pi.zero_apply,zero_mul,add_zero,columnFDeriv_apply (hY.differentiableAt (by decide))]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  ring

end QG.Scalar.Measurements.Stations
