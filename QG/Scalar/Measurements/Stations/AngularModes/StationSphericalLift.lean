import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalStationary
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalAux
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalData
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalFlow
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalMetric
import QG.Scalar.Geometry.Dirichlet.BranchInverse
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! The actual lift and the signed metric path on one orthogonally invariant ball. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open private rotate_ball rotate_xNorm from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {C : Chart c}

/-- Uniqueness in the canonical auxiliary radius applies simultaneously
to every orthogonal image, including the reflected input. -/
theorem stationSpherical_lift (e : Canonical.Evolution C) :
    ∃ r > (0:ℝ), r ≤ e.radius ∧ ∀ {y z : Amp}, SmoothEnergy y → SmoothEnergy z →
      inBall r y → ∀ U : Space3 ≃ₗᵢ[ℝ] Space3, z =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U y →
        e.lift z = rotatedAux U (e.lift y) := by
  let B := e.stationaryBranch
  obtain ⟨K,hK,hAux⟩ := stationSpherical_aux
  obtain ⟨r,hr,hr',hSmall⟩ := stationaryClass_small B e.positive.1 (div_pos B.positive hK)
  refine ⟨r,hr,hr',?_⟩
  intro y z hy hz hby U h
  have hY : inBall e.radius y := ⟨hby.1,hby.2.trans_le hr'⟩
  have hZ : inBall e.radius z := (RegularSlices.inBall_congr h).mpr (rotate_ball U hY)
  have hs := (e.constrained y hY hy).1
  have hsize : SmallBranch.smallAux (B.auxRadius / K) (e.lift y) :=
    ⟨(B.chosen y hY hy).1,(le_add_of_nonneg_left (xNorm_nonneg _ _)).trans_lt
      (hSmall y hby hy)⟩
  have hrU := hAux hs hsize U
  rw [mul_div_cancel₀ _ hK.ne'] at hrU
  exact (B.unique z hZ hz _ (stationSpherical_stationary U hy hz
    ((data_congr h).trans (stationSpherical_data U hy)) hs hrU) hrU).symm

/-- One order-six input bound for the whole prescribed signed strip.
The metric equality is for the original paths at the same time. -/
theorem stationSpherical_path (e : Canonical.Evolution C) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {y z : Amp}, SmoothEnergy y → SmoothEnergy z →
      xNorm 6 y ≤ d → ∀ U : Space3 ≃ₗᵢ[ℝ] Space3, z =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U y →
      ∀ t : ℝ, |t| ≤ τ → ∀ (r : Space3) (v w : Four),
        ScalarModel.metricPair (metricPath c e.lift (e.flow z) (t,U r)) (v.1,U v.2) (w.1,U w.2) =
          ScalarModel.metricPair (metricPath c e.lift (e.flow y) (t,r)) v w := by
  obtain ⟨r,hr,_,hLift⟩ := stationSpherical_lift e
  have hB : 0 < e.bound := zero_lt_one.trans_le e.positive.2.2.2.1
  let d := min e.small (min (e.time / τ) (r / 2 / e.bound))
  have hd : d ∈ Ioc 0 e.small :=
    ⟨lt_min e.positive.2.1 (lt_min (div_pos e.positive.2.2.1 hτ)
      (div_pos (half_pos hr) hB)),min_le_left ..⟩
  have ht : τ ≤ e.time / d := by
    rw [le_div_iff₀ hd.1,mul_comm]
    exact (le_div_iff₀ hτ).mp ((min_le_right ..).trans (min_le_left ..))
  have hR : e.bound * d < r := by
    rw [mul_comm]
    exact ((le_div_iff₀ hB).mp
      (show d ≤ r / 2 / e.bound from (min_le_right ..).trans (min_le_right ..))).trans_lt
        (half_lt_self hr)
  refine ⟨d,hd.1,?_⟩
  intro y z hy hz hs U h t hT x v w
  have hzs : xNorm 6 z ≤ d := by rw [xNorm_congr h,rotate_xNorm]; exact hs
  have h₀ := hT.trans ht
  have hEq := stationSpherical_flow e U hd hy hz hs h h₀
  have hY := e.evolution y d hy hs hd
  have hyt := (hY.1.2 t (abs_le.mp h₀)).2.1
  have hzt := ((e.evolution z d hz hzs hd).1.2 t (abs_le.mp h₀)).2.1
  have hb : inBall r (e.flow y t) := ⟨hyt 2,
    ((lower_X (show 2 ≤ 6 by decide) (hyt 6)).2.trans (hY.2.2 t h₀).1).trans_lt hR⟩
  simp only [metricPath,hLift hyt hzt hb U hEq]
  exact stationSpherical_metric c U ((data_congr hEq).trans (stationSpherical_data U hyt))
    (e.lift (e.flow y t)) x v w

end QG.Scalar.Measurements.Stations
