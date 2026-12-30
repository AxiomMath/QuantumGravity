import QG.Scalar.Fields.Newton.Cubic.NewtonBareMomentum
import QG.Scalar.Scattering.UpperClock.Energy.FittedStationaryRotationDensity
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The spatial label charge and density in the stationary energy ball. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Scattering.FittedStationaryRotation (energyData_dense)
open private flux_eq_pair fluxWeight_times_norm from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private endpoint_energy_charge_tendsto from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

set_option autoImplicit false
set_option synthInstance.maxSize 2048

theorem cone_label_flux (c : Constants) (z : Label) :
    flux (energyData c z) = momentum3 z := by
  apply PiLp.ext
  intro j
  rw [flux_eq_pair j (Canonical.CarrierLabels.smoothLabels c z 0), ← newton_bare_momentum c z j]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  have hScale : fluxWeight j k * (Real.sqrt (c.hbar * ‖k‖))^2 = c.hbar * k j := by
    rw [Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)), mul_left_comm, fluxWeight_times_norm]
  have hScaleC : (fluxWeight j k : ℂ) * (Real.sqrt (c.hbar * ‖k‖) : ℂ)^2 =
      ((c.hbar * k j : ℝ) : ℂ) := by exact_mod_cast hScale
  simp only [fluxAmp, energyData, toEnergy, weightedAmp, weightAmp, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  rw [← hScaleC]
  ring

/-- The label inequality extends to the whole screened stationary ball at
the same radius, using the strong order-two approximations. -/
theorem cone_energy_density {c : Constants} (B : StationaryEnergy c)
    {ρ : ℝ} (hρB : ρ ≤ B.radius)
    (h : ∀ z : Label, inBall ρ (energyData c z) → ‖momentum3 z‖ ≤ B.E (energyData c z))
    {y : Amp} (hy : inBall ρ y) : ‖flux y‖ ≤ B.E y := by
  let δ := ρ - xNorm 2 y
  let ε (n : ℕ) := δ * (1 / ((n : ℝ) + 1))
  have hδ : 0 < δ := sub_pos.mpr hy.2
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεδ (n : ℕ) : ε n ≤ δ := by
    apply mul_le_of_le_one_right hδ.le
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hεLim : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  choose z hz using fun n => energyData_dense c hy.1 (hε n)
  let v (n : ℕ) := energyData c (z n)
  have hv (n : ℕ) : X 2 (v n) := Canonical.CarrierLabels.smoothLabels c (z n) 2
  have hSub (n : ℕ) : X 2 (v n - y) := x_sub (hv n) hy.1
  have hvBall (n : ℕ) : inBall ρ (v n) := by
    refine ⟨hv n, ?_⟩
    have hAdd := xNorm_add_le (hSub n) hy.1
    rw [sub_add_cancel] at hAdd
    exact hAdd.trans_lt ((add_lt_add_left ((hz n).trans_le (hεδ n)) (xNorm 2 y)).trans_eq
      (sub_add_cancel _ _))
  have hCoord : Tendsto (fun n => coordinates 2 (v n)) atTop (𝓝 (coordinates 2 y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hεLim
    rw [dist_eq_norm, ← coordinates_sub (hv n) hy.1]
    exact (coordinates_norm_le_xNorm (hSub n)).trans (hz n).le
  have hNorm : Tendsto (fun n => normAmp (v n - y)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun n => (amplitude_norm_of_X (hSub n)).2.trans (hz n).le) hεLim
  have hCharge := endpoint_energy_charge_tendsto (fun n => (amplitude_norm_of_X (hv n)).1)
    (amplitude_norm_of_X hy.1).1 hNorm
  have hBall : coordinates 2 y ∈ Metric.ball (0 : Phase) B.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt (hy.2.trans_le hρB)
  have hEnergy : Tendsto (fun n => B.E (v n)) atTop (𝓝 (B.E y)) :=
    (B.energy_analytic _ hBall).continuousAt.tendsto.comp hCoord
  refine le_of_tendsto_of_tendsto hCharge.snd_nhds.norm hEnergy
    (Eventually.of_forall fun n => ?_)
  change ‖flux (energyData c (z n))‖ ≤ B.E (energyData c (z n))
  rw [cone_label_flux]
  exact h (z n) (hvBall n)

end QG.Scalar.Dynamics.Radiation
