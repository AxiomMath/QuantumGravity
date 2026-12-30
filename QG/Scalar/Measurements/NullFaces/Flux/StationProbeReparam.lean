import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! The scalar wave equation in the conformal coordinates. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterReduced_angular_smooth
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false

/-- The two null directions transform the radial equation into the wave residual. -/
theorem stationProbeReparam {p : ℝ × ℝ} {Q : ℝ × ℝ → ℝ × ℝ}
    {Z d ρ W : ℝ × ℝ → ℝ} {κ V : ℝ}
    (hQ : ContDiffAt ℝ 2 Q p) (hZ : ContDiffAt ℝ 2 Z (Q p))
    (hd : DifferentiableAt ℝ d (Q p)) (hρ : DifferentiableAt ℝ ρ p)
    (hConst : fderiv ℝ ρ p (1,-1) = 0)
    (hOutgoing : ∀ᶠ q in 𝓝 p, fderiv ℝ Q q (1,1) = (-2*ρ q, ρ q * d (Q q)))
    (hIncoming : fderiv ℝ Q p (1,-1) = (0,-κ))
    (hEq : 2 * radialSliceDeriv (angularSliceDeriv Z) (Q p) =
      radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) (Q p) - V * Z (Q p))
    (hW : W p = ρ p * κ * V) :
    stationWaveResidual W (Z ∘ Q) p = 0 := by
  let Y := Z ∘ Q
  let A := fun q => 2 * angularSliceDeriv Z q - d q * radialSliceDeriv Z q
  have hY : ContDiffAt ℝ 2 Y p := hZ.comp p hQ
  have hQ' := hQ.differentiableAt (by norm_num)
  have hZu := (seedMasterReduced_angular_smooth hZ).differentiableAt_one
  have hZr := (radialSliceDeriv_contDiffAt (m := 1) hZ).differentiableAt_one
  have hYu := (seedMasterReduced_angular_smooth hY).differentiableAt_one
  have hYr := (radialSliceDeriv_contDiffAt (m := 1) hY).differentiableAt_one
  have hProd : DifferentiableAt ℝ (fun q => d q * radialSliceDeriv Z q) (Q p) := hd.mul hZr
  have hA : DifferentiableAt ℝ A (Q p) := (hZu.const_mul 2).sub hProd
  have hPlus : ((1,1) : ℝ × ℝ) = (1,0) + (0,1) := by ext <;> norm_num
  have hMinus : ((1,-1) : ℝ × ℝ) = (1,0) - (0,1) := by ext <;> norm_num
  have hSum : (fun q => fderiv ℝ Y q (1,1)) =ᶠ[𝓝 p]
      (fun q => angularSliceDeriv Y q + radialSliceDeriv Y q) := by
    filter_upwards [hY.eventually (by norm_num)] with q hYq
    have h := hYq.differentiableAt (by norm_num)
    rw [hPlus, map_add, ← angularSliceDeriv_eq h, ← radialSliceDeriv_eq h]
  have hWave : fderiv ℝ (fun q => fderiv ℝ Y q (1,1)) p (1,-1) =
      angularSliceDeriv (angularSliceDeriv Y) p - radialSliceDeriv (radialSliceDeriv Y) p := by
    rw [hSum.fderiv_eq, fderiv_fun_add hYu hYr, add_apply, hMinus,
      map_sub, map_sub, ← angularSliceDeriv_eq hYu, ← radialSliceDeriv_eq hYu,
      ← angularSliceDeriv_eq hYr, ← radialSliceDeriv_eq hYr, radial_angular_comm hY]
    ring
  have hOut : (fun q => fderiv ℝ Y q (1,1)) =ᶠ[𝓝 p]
      (fun q => -ρ q * A (Q q)) := by
    filter_upwards [hQ.eventually (by norm_num),
      hQ.continuousAt.tendsto.eventually (hZ.eventually (by norm_num)), hOutgoing]
      with q hQq hZq hq
    have hqQ := hQq.differentiableAt (by norm_num)
    have hqZ := hZq.differentiableAt (by norm_num)
    have hDirection : ((-2*ρ q, ρ q * d (Q q)) : ℝ × ℝ) =
        (-2*ρ q) • ((1,0) : ℝ × ℝ) + (ρ q * d (Q q)) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    change fderiv ℝ (Z ∘ Q) q (1,1) = _
    rw [fderiv_comp q hqZ hqQ, ContinuousLinearMap.comp_apply, hq, hDirection, map_add,
      map_smul, map_smul, ← angularSliceDeriv_eq hqZ, ← radialSliceDeriv_eq hqZ]
    simp only [A, smul_eq_mul]
    ring
  have hARad : radialSliceDeriv A (Q p) = -(V * Z (Q p)) := by
    rw [radialSliceDeriv_eq hA]
    change fderiv ℝ (fun q => 2 * angularSliceDeriv Z q - d q * radialSliceDeriv Z q)
      (Q p) (0,1) = _
    rw [fderiv_fun_sub (hZu.const_mul 2) hProd, sub_apply,
      fderiv_const_mul hZu, smul_apply, smul_eq_mul,
      ← radialSliceDeriv_eq hZu, ← radialSliceDeriv_eq hProd, hEq]
    ring
  have hReparam : fderiv ℝ (A ∘ Q) p (1,-1) = (-κ) * radialSliceDeriv A (Q p) := by
    have hDirection : ((0,-κ) : ℝ × ℝ) = (-κ) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    rw [fderiv_comp p hA hQ', ContinuousLinearMap.comp_apply, hIncoming, hDirection,
      map_smul, smul_eq_mul, ← radialSliceDeriv_eq hA]
  have hPullback : fderiv ℝ (fun q => fderiv ℝ Y q (1,1)) p (1,-1) =
      -(ρ p * κ * V) * Z (Q p) := by
    rw [hOut.fderiv_eq]
    change fderiv ℝ (fun q => (-ρ) q * (A ∘ Q) q) p (1,-1) = _
    rw [fderiv_fun_mul hρ.neg (hA.comp p hQ')]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.neg_apply,
      fderiv_neg, neg_apply, hConst, neg_zero, mul_zero, add_zero,
      hReparam, hARad]
    ring
  change stationWaveResidual W Y p = 0
  unfold stationWaveResidual
  rw [← hWave, hPullback, hW]
  change -(ρ p * κ * V) * Z (Q p) + ρ p * κ * V * Z (Q p) = 0
  ring

end QG.Scalar.Measurements.Stations
