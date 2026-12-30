import QG.Scalar.Fields.Newton.Angular.HighWordVelocity
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

/-! Backward free flight removes the homogeneous part of a solved velocity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X x_add x_smul xNorm_nonneg xNorm_sq)
open QG.Canonical.SmallBranch (coordinates_congr)
open private vectorField_order_bound from QG.Scalar.Fields.Newton.Angular.HighWordVelocity
open private vectorField_sub from QG.Scalar.Geometry.Flow.ForcedRelative
open private coordinates_eq_of_xWeight_eq from QG.Scalar.Geometry.Flow.ScaleLimit
open private flightTwo flightTwo_hasDerivAt flightTwo_coordinates
  from QG.Scalar.Fields.Peierls.WaitSecondVariation
open private weight_order_two coordinates_weight_zero weight_freeFlight generator_weighted_flight
  from QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem forced_flight_sub (t : ℝ) (g h : Amp) :
    freeFlight t (g - h) = freeFlight t g - freeFlight t h := by
  funext k i
  simp only [freeFlight, Pi.sub_apply, mul_sub]

private theorem flightTwo_at_order (m : ℕ) (t : ℝ) {u : Amp} (hu : X (m + 2) u) :
    flightTwo t (coordinates (m + 2) u) = coordinates m (freeFlight t u) := by
  have hX : X 2 (xWeight m u) := by rw [X, weight_order_two]; exact hu
  rw [← coordinates_eq_of_xWeight_eq (weight_order_two m u), flightTwo_coordinates t hX,
    phaseFreeFlight_coordinates t (lower_X (by decide) hX).1,
    ← weight_freeFlight, coordinates_weight_zero]

private theorem flightSpeed_at_order (m : ℕ) (t : ℝ) {u : Amp} (hu : X (m + 2) u) :
    flightSpeed t (coordinates (m + 2) u) = coordinates m (freeFlight t (vectorField u)) := by
  have hX : X 2 (xWeight m u) := by rw [X, weight_order_two]; exact hu
  have hWeight : vectorField (xWeight m u) = xWeight m (vectorField u) := by
    simpa only [freeFlight_zero] using generator_weighted_flight m 0 u
  rw [← coordinates_eq_of_xWeight_eq (weight_order_two m u), flightSpeed_coordinates t hX,
    hWeight, ← weight_freeFlight, coordinates_weight_zero]

private theorem solved_eventually_X {ρ T : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (hSolve : solves ρ grad z y T) (m : ℕ) {s : ℝ} (hs : s ∈ Icc (-T) T) :
    ∀ᶠ u in 𝓝 s, X m (y u) := by
  have hSolveₛ := hSolve.2 s hs
  have hX := hSolveₛ.2.1 m
  have hNear : ∀ᶠ h in 𝓝 (0 : ℝ), X m (y (s + h)) := by
    rw [← nhdsNE_sup_pure, eventually_sup]
    constructor
    · have hNonzero : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
      filter_upwards [(hSolveₛ.2.2 m).2.1, hNonzero] with h hh hn
      have hne : h ≠ 0 := hn
      have hDiff := x_smul h hh
      change X m (h • (h⁻¹ • (y (s + h) - y s))) at hDiff
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul] at hDiff
      simpa only [sub_add_cancel] using x_add hDiff hX
    · simpa only [eventually_pure, add_zero] using hX
  have hShift : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 0) := by
    have hCont : ContinuousAt (fun u : ℝ => u - s) s := by fun_prop
    simpa only [sub_self] using hCont.tendsto
  exact (hShift.eventually hNear).mono fun u hu => by
    change X m (y (s + (u - s))) at hu
    rwa [show s + (u - s) = u by ring] at hu

/-- In the frame rotating backward from the current time, the weighted
coordinate derivative is the free rotation of the residual velocity. -/
theorem high_forced_flight_hasDerivAt {ρ T : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (hSolve : solves ρ grad z y T) (m : ℕ) {s : ℝ} (hs : |s| ≤ T)
    (hg : SmoothEnergy (grad (y s))) :
    HasDerivAt (fun u => coordinates m (freeFlight (-u) (y u)))
      (coordinates m (freeFlight (-s) (vectorField (grad (y s) - y s)))) s := by
  have hsMem := abs_le.mp hs
  have hy := (hSolve.2 s hsMem).2.1
  have hDate : HasDerivAt (fun u => flightTwo (-u)) (-flightSpeed (-s)) s := by
    simpa only [Function.comp_def, neg_one_smul] using
      (flightTwo_hasDerivAt (-s)).scomp s (hasDerivAt_id' s).neg
  have hD := hDate.clm_apply (solves_coordinates_hasDerivAt hSolve (m + 2) s hsMem)
  have hG := (vectorField_order_bound (m + 2) (hg (m + 2 + 1))).1
  change HasDerivAt (fun u => flightTwo (-u) (coordinates (m + 2) (y u)))
    ((-flightSpeed (-s)) (coordinates (m + 2) (y s)) +
      flightTwo (-s) (coordinates (m + 2) (vectorField (grad (y s))))) s at hD
  rw [neg_apply, flightSpeed_at_order m (-s) (hy (m + 2)),
    flightTwo_at_order m (-s) hG, neg_add_eq_sub] at hD
  have hGrad : X m (freeFlight (-s) (vectorField (grad (y s)))) :=
    freeFlight_X _ (vectorField_order_bound m (hg (m + 1))).1
  have hBase : X m (freeFlight (-s) (vectorField (y s))) :=
    freeFlight_X _ (vectorField_order_bound m (hy (m + 1))).1
  rw [vectorField_sub, forced_flight_sub, coordinates_sub hGrad hBase]
  exact hD.congr_of_eventuallyEq ((solved_eventually_X hSolve (m + 2) hsMem).mono
    fun u hu => (flightTwo_at_order m (-u) hu).symm)

private theorem forced_flight_hilbert_norm {m : ℕ} {u : Amp} (hu : X m u) :
    ‖phaseEquiv.symm (coordinates m u)‖ = xNorm m u := by
  rw [PiLp.norm_eq_of_L2]
  change Real.sqrt (∑ i, ‖coordinates m u i‖ ^ 2) = xNorm m u
  rw [← xNorm_sq hu, Real.sqrt_sq (xNorm_nonneg m u)]

/-- On either signed segment, the error from free flight is bounded in
order `m` by time times the uniform order-`m + 1` gradient residual. -/
theorem high_forced_flight {ρ T t U : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (hSolve : solves ρ grad z y T) (hz : SmoothEnergy z) (m : ℕ) (ht : |t| ≤ T)
    (hForce : ∀ s ∈ uIcc 0 t, SmoothEnergy (grad (y s)) ∧ xNorm (m + 1) (grad (y s) - y s) ≤ U) :
    xNorm m (y t - freeFlight t z) ≤ 2 * |t| * U := by
  have hZero : |(0 : ℝ)| ≤ T := abs_zero.le.trans ((abs_nonneg t).trans ht)
  have hArc : uIcc 0 t ⊆ Icc (-T) T := uIcc_subset_Icc (abs_le.mp hZero) (abs_le.mp ht)
  let v (s : ℝ) := freeFlight (-s) (y s)
  let a (s : ℝ) := freeFlight (-s) (vectorField (grad (y s) - y s))
  let P (s : ℝ) := phaseEquiv.symm (coordinates m (v s))
  have hDerivative (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt P (phaseEquiv.symm (coordinates m (a s))) s :=
    phaseEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (high_forced_flight_hasDerivAt hSolve m (abs_le.mpr (hArc hs)) (hForce s hs).1)
  have hSpeed (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖phaseEquiv.symm (coordinates m (a s))‖ ≤ U := by
    have hy := (hSolve.2 s (hArc hs)).2.1
    have hForceₛ := hForce s hs
    have hV := vectorField_order_bound m (x_sub (hForceₛ.1 (m + 1)) (hy (m + 1)))
    rw [forced_flight_hilbert_norm (freeFlight_X (-s) hV.1)]
    exact (newton_free_flight_xNorm m (-s) _).trans_le (hV.2.trans hForceₛ.2)
  have hMean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDerivative s hs).hasDerivWithinAt) hSpeed left_mem_uIcc right_mem_uIcc
  have hVₜ : X m (v t) := freeFlight_X _ ((hSolve.2 t (abs_le.mp ht)).2.1 m)
  have hV₀ : coordinates m (v 0) = coordinates m z := by
    simp only [v, neg_zero, freeFlight_zero]
    exact coordinates_congr ((hSolve.2 0 (abs_le.mp hZero)).2.1 m) (hz m) hSolve.1
  have hError : xNorm m (y t - freeFlight t z) = ‖P t - P 0‖ := calc
    _ = xNorm m (freeFlight (-t) (y t - freeFlight t z)) :=
      (newton_free_flight_xNorm m (-t) _).symm
    _ = xNorm m (v t - z) := by
      rw [forced_flight_sub, ← freeFlight_add_time, add_neg_cancel, freeFlight_zero]
    _ = _ := by
      rw [← forced_flight_hilbert_norm (x_sub hVₜ (hz m)), coordinates_sub hVₜ (hz m), map_sub]
      simp only [P, hV₀]
  have hU : 0 ≤ U := (xNorm_nonneg _ _).trans (hForce t right_mem_uIcc).2
  rw [hError]
  calc
    _ ≤ U * |t| := by simpa only [sub_zero, Real.norm_eq_abs] using hMean
    _ ≤ 2 * |t| * U := by nlinarith only [mul_nonneg hU (abs_nonneg t)]

end QG.Scalar.Fields
