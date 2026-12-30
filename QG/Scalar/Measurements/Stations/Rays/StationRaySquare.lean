import QG.Scalar.Measurements.Stations.Rays.StationCapOrders
import QG.Scalar.Measurements.Stations.Rays.StationCapSum

/-! The modal affine energy as a first-order square and a rim term. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private stationCap_hardy from QG.Scalar.Measurements.Stations.Rays.StationCapOrders

set_option autoImplicit false

theorem stationRaySquare {d : ℝ} (hd : 0 < d) (n : ℕ) {W : ℝ → ℝ}
    (hW : ∀ s ∈ Icc 0 d, ContDiffAt ℝ 1 W s) (h₀ : W 0 = 0) :
    IntervalIntegrable (fun s => (deriv W s + (n:ℝ)*(W s/s))^2) volume 0 d ∧
    (∫ s in (0:ℝ)..d, (deriv W s + (n:ℝ)*(W s/s))^2) =
      stationCapMode d n W + (n:ℝ)*(W d)^2/d := by
  let q (s : ℝ) := W s / s
  let F (s : ℝ) := (W s)^2 / s
  let G (s : ℝ) := 2 * deriv W s * q s - (q s)^2
  let E (s : ℝ) := (deriv W s)^2 + (n:ℝ)*(n+1)*(q s)^2
  obtain ⟨hD, hQ, _⟩ := stationCap_hardy hd hW h₀
  have hWCont : ContinuousOn W (Ioo 0 d) :=
    fun s hs => (hW s (Ioo_subset_Icc_self hs)).continuousAt.continuousWithinAt
  have hQCont : ContinuousOn q (Ioo 0 d) :=
    hWCont.div continuousOn_id fun _ hs => hs.1.ne'
  have hDLp : MemLp (deriv W) 2 (volume.restrict (Ioo 0 d)) :=
    (memLp_two_iff_integrable_sq (measurable_deriv W).aestronglyMeasurable).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 hD)
  have hQLp : MemLp q 2 (volume.restrict (Ioo 0 d)) :=
    (memLp_two_iff_integrable_sq (hQCont.aestronglyMeasurable measurableSet_Ioo)).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1 hQ)
  have hProd : IntervalIntegrable (fun s => deriv W s * q s) volume 0 d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).2 (hDLp.integrable_mul hQLp)
  have hG : IntervalIntegrable G volume 0 d := by
    simpa only [G, mul_assoc] using (hProd.const_mul 2).sub hQ
  have hE : IntervalIntegrable E volume 0 d := hD.add (hQ.const_mul _)
  have hDeriv (s : ℝ) (hs : s ∈ Ioo 0 d) : HasDerivAt F (G s) s := by
    have hw := ((hW s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
    apply ((hw.fun_pow 2).fun_div (hasDerivAt_id' s) hs.1.ne').congr_deriv
    simp only [G, q, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hs.1.ne']
  have hAtZero := ((hW 0 ⟨le_rfl, hd.le⟩).differentiableAt (by norm_num)).hasDerivAt
  have hQuotient : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 (deriv W 0)) := by
    simpa only [q, zero_add, h₀, sub_zero, smul_eq_mul, div_eq_inv_mul]
      using hAtZero.tendsto_slope_zero_right
  have hZero : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hCont : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
      hAtZero.continuousAt.continuousWithinAt
    have hWZero : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rwa [h₀] at hCont
    simpa only [F, q, pow_two, mul_div_assoc, zero_mul] using hWZero.mul hQuotient
  have hEnd : Tendsto F (𝓝[<] d) (𝓝 (F d)) :=
    (((hW d ⟨hd.le, le_rfl⟩).continuousAt.pow 2).div continuousAt_id hd.ne').continuousWithinAt
  have hBoundary : (∫ s in (0:ℝ)..d, G s) = (W d)^2/d := by
    simpa only [F, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hd hDeriv hG hZero hEnd
  have hSquare : (fun s => (deriv W s + (n:ℝ)*(W s/s))^2) =
      fun s => E s + (n:ℝ) * G s := by
    funext s
    dsimp only [E, G, q]
    ring
  rw [hSquare]
  refine ⟨hE.add (hG.const_mul _), ?_⟩
  rw [intervalIntegral.integral_add hE (hG.const_mul _), intervalIntegral.integral_const_mul,
    hBoundary]
  simp only [stationCapMode, E, q, mul_div_assoc]

end QG.Scalar.Measurements.Stations
