import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! Time switching of the scalar wave residual. -/

noncomputable section

open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The switched homogeneous scalar field has precisely the time product-rule source. -/
theorem stationLowSwitch {W Y : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hY : ContDiffAt ℝ 2 Y p) (h : stationWaveResidual W Y p = 0)
    {j : ℝ → ℝ} (hj : ContDiffAt ℝ 2 j p.1) :
    stationWaveResidual W (fun q => j q.1 * Y q) p =
      2 * deriv j p.1 * angularSliceDeriv Y p + deriv (deriv j) p.1 * Y p := by
  let T (s : ℝ) := Y (s,p.2)
  let X (r : ℝ) := Y (p.1,r)
  have hT : ContDiffAt ℝ 2 T p.1 :=
    hY.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hFirst : deriv (fun s => j s * T s) =ᶠ[𝓝 p.1]
      fun s => deriv j s * T s + j s * deriv T s := by
    filter_upwards [hj.eventually (by simp), hT.eventually (by simp)] with s hjs hTs
    exact deriv_fun_mul (hjs.differentiableAt (by decide)) (hTs.differentiableAt (by decide))
  have hj' : ContDiffAt ℝ 1 (deriv j) p.1 := hj.derivWithin (by decide)
  have hT' : ContDiffAt ℝ 1 (deriv T) p.1 := hT.derivWithin (by decide)
  have hSecond : deriv (deriv (fun s => j s * T s)) p.1 =
      deriv (deriv j) p.1 * T p.1 + deriv j p.1 * deriv T p.1 +
        (deriv j p.1 * deriv T p.1 + j p.1 * deriv (deriv T) p.1) := by
    rw [hFirst.deriv_eq]
    have hLeft := hj'.differentiableAt_one.hasDerivAt.fun_mul
      (hT.differentiableAt (by decide)).hasDerivAt
    have hRight := (hj.differentiableAt (by decide)).hasDerivAt.fun_mul
      hT'.differentiableAt_one.hasDerivAt
    exact (hLeft.fun_add hRight).deriv
  have hHom : deriv (deriv T) p.1 - deriv (deriv X) p.2 + W p * Y p = 0 := h
  change deriv (deriv (fun s => j s * T s)) p.1 -
      deriv (deriv (fun r => j p.1 * X r)) p.2 + W p * (j p.1 * Y p) =
    2 * deriv j p.1 * deriv T p.1 + deriv (deriv j) p.1 * Y p
  rw [hSecond, deriv_const_mul_field', deriv_const_mul_field]
  rw [show T p.1 = Y p by rfl]
  linear_combination j p.1 * hHom

end QG.Scalar.Measurements.Stations
