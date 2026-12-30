import QG.Geometry.Constraints.CutoffApproximation
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
import QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed

/-! Uniform weighted data bounds on the signed seed solutions. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations
open _root_.QG.Geometry (spatial_congr_nhds spatialDerivative_zero)
open Canonical.BH.RegularFlow (Phase coordinates)
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open _root_.QG.Scalar.Geometry (coordinates_norm_le_xNorm positionDerivativeEvaluation
  positionDerivativeEvaluation_bound positionDerivativeEvaluation_eq velocityDerivativeEvaluation
  velocityDerivativeEvaluation_bound velocityDerivativeEvaluation_eq)
open private compactDataBound from QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily
open private entranceSeedPlane entranceSeedParameters_continuous from QG.Scalar.Measurements.Stations.Optics.StationEntranceSeed

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem flight_prior_data {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {p : Param}
    (B : SeedBox e hχ b τ p) (G : QG.Scalar.Geometry.EinsteinFlow c)
    (hFlow : e.flow = G.flow) {d : ℝ} (hd : d ∈ Ioc 0 G.size)
    (hSize : ∀ θ ∈ Metric.closedBall p B.r, xNorm 6 (energyData c (B.z θ)) ≤ d)
    (hTime : τ ≤ G.time / d)
    (hSupport : ∃ R : ℝ, ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Icc (-τ) τ,
      let y := G.flow (energyData c (B.z θ)) t
      ∀ i r, R < ‖r‖ → position y i r = 0 ∧ velocity y i r = 0) :
    ∀ m, ∃ C ≥ (0:ℝ), ∀ θ ∈ Metric.closedBall p B.r, ∀ t ∈ Icc (-τ) τ,
      uniformData m C (e.flow (energyData c (B.z θ)) t) := by
  classical
  let K := seedLabel c χ '' Metric.closedBall p B.r
  have hSeed : Continuous (seedLabel c χ) :=
    (entranceSeedPlane χ).continuous_of_finiteDimensional.comp (entranceSeedParameters_continuous c)
  have hK : IsCompact K := (isCompact_closedBall p B.r).image hSeed
  have hLabel (θ : Param) (hθ : θ ∈ Metric.closedBall p B.r) : B.z θ ∈ K :=
    ⟨θ, hθ, (B.label θ (B.covers hθ)).symm⟩
  choose A hData using fun m => compactDataBound (c := c) (stationEntrance_seedDirections χ) K hK
    (stationEntrance_seedImage_span c χ (Metric.closedBall p B.r)) m
  obtain ⟨M, hUniform⟩ := G.uniform d (G.public_size hd) A
  obtain ⟨R, hOutside⟩ := hSupport
  intro m
  have hOrder (a : Fin m → Axis) : (List.ofFn a).length + 2 ≤ m + 2 := by simp
  choose P hP hPosition using fun a => positionDerivativeEvaluation_bound (hOrder a)
  choose V hV hVelocity using fun a => velocityDerivativeEvaluation_bound (hOrder a)
  let D := ∑ a : Fin m → Axis, (P a + V a)
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => add_nonneg (hP a).le (hV a).le
  have hSizes (a : Fin m → Axis) : P a + V a ≤ D :=
    Finset.single_le_sum (fun j _ => add_nonneg (hP j).le (hV j).le) (Finset.mem_univ a)
  let N := max 0 (M (m+2))
  have hN : 0 ≤ N := le_max_left _ _
  let W := Real.sqrt (1 + (max R 0)^2)
  have hW : 1 ≤ W := Real.one_le_sqrt.mpr (by linarith only [sq_nonneg (max R 0)])
  let C := max (M m) (D * N * W^(m+2))
  have hWeighted : D * N * W^(m+2) ≤ C := le_max_right _ _
  have hC : 0 ≤ C :=
    (mul_nonneg (mul_nonneg hD hN) (pow_nonneg (zero_le_one.trans hW) _)).trans hWeighted
  refine ⟨C, hC, ?_⟩
  intro θ hθ t ht
  rw [hFlow]
  let z := energyData c (B.z θ)
  let y := G.flow z t
  have hz : SmoothEnergy z := Canonical.CarrierLabels.smoothLabels c _
  have hTime' : |t| ≤ 4 * G.time / d :=
    (abs_le.mpr ht).trans (hTime.trans (G.public_time hd.1).le)
  have hy : SmoothEnergy y :=
    ((G.solved z hz d (hSize θ hθ) (G.public_size hd)).1.2 t (abs_le.mp hTime')).2.1
  have hNorm (j : ℕ) : xNorm j y ≤ M j :=
    hUniform z hz (hSize θ hθ) (fun j => ((hData j).2 _ (hLabel θ hθ)).1) t hTime' j
  have hCoordinate : ‖coordinates (m+2) y‖ ≤ N :=
    (coordinates_norm_le_xNorm (hy (m+2))).trans ((hNorm (m+2)).trans (le_max_right _ _))
  have hRead {J : Phase →L[ℝ] ℝ} (hJ : ‖J‖ ≤ D) :
      ‖J (coordinates (m+2) y)‖ ≤ D*N :=
    (J.le_opNorm _).trans (mul_le_mul hJ hCoordinate (norm_nonneg _) hD)
  refine ⟨(hNorm m).trans (le_max_left _ _), ?_⟩
  intro a i r
  by_cases hr : ‖r‖ ≤ R
  · have hBracket : bracket r ≤ W :=
      Real.sqrt_le_sqrt (add_le_add (le_refl (1 : ℝ))
        (pow_le_pow_left₀ (norm_nonneg _) (hr.trans (le_max_left R 0)) 2))
    have hPower {j : ℕ} (hj : j ≤ m+2) : bracket r ^ j ≤ W^(m+2) :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket j).trans (pow_le_pow_right₀ hW hj)
    have hp : |spatialDerivative (position y i) (List.ofFn a) r| ≤ D*N := by
      rw [← positionDerivativeEvaluation_eq (hOrder a) hy i r, ← Real.norm_eq_abs]
      exact hRead ((hPosition a i r).trans ((le_add_of_nonneg_right (hV a).le).trans (hSizes a)))
    have hv : |spatialDerivative (velocity y i) (List.ofFn a) r| ≤ D*N := by
      rw [← velocityDerivativeEvaluation_eq (hOrder a) hy i r, ← Real.norm_eq_abs]
      exact hRead ((hVelocity a i r).trans ((le_add_of_nonneg_left (hP a).le).trans (hSizes a)))
    exact ⟨(mul_le_mul hp (hPower (by omega)) (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg hD hN)).trans hWeighted,
      (mul_le_mul hv (hPower le_rfl) (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg hD hN)).trans hWeighted⟩
  · have hNear : ∀ᶠ s : Space3 in 𝓝 r, R < ‖s‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hr))
    have hZero {f : Function3} (hf : ∀ s, R < ‖s‖ → f s = 0) :
        spatialDerivative f (List.ofFn a) r = 0 := by
      have hLocal : f =ᶠ[𝓝 r] (0 : Function3) := hNear.mono hf
      simpa only [spatialDerivative_zero, Pi.zero_apply] using
        (spatial_congr_nhds hLocal (List.ofFn a)).eq_of_nhds
    have hp := hZero (fun s hs => (hOutside θ hθ t ht i s hs).1)
    have hv := hZero (fun s hs => (hOutside θ hθ t ht i s hs).2)
    simp only [hp, hv, abs_zero, zero_mul]
    exact ⟨hC, hC⟩

end QG.Scalar.Fields
