import QG.Scalar.Laboratory.Newton.Densities.NewtonTrialGradient
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledEinsteinTrial

/-! A common mass-scale cap for the finite Newton energy and its reference gradient. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering Canonical Canonical.RadialDelay Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- One positive cap supplies the opening, analytic dilation, Taylor saturation,
and unit weak-Hessian margins before choosing any controlled stage. -/
theorem newton_energy_cap (c : Constants) {r K M : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hM : 0 < M) :
    ∃ a₀ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Ioc 0 a₀ →
      ∀ {x : Realized c} {W : Windows} {m : ℕ} {A : CellRegion.Data x W a m}
        {b L : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages A b L C₀),
      P.controls →
      let t := 4 * Real.sqrt (c.mass * a)
      a ≤ 1 ∧ newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀ ∧
        3 * Real.sqrt (c.mass * (2 * a)) <
          min (einsteinStationary c).radius (newton_scaled_gradient c).choose ∧
        t ≤ r ∧ K * t ^ 7 ≤ P.b₀ * a ^ 3 ∧ P.b₀ * a ^ 3 ≤ 1 ∧ M * Real.sqrt a ≤ 1 := by
  let T := 4 * Real.sqrt c.mass
  let ρ := min (einsteinStationary c).radius (newton_scaled_gradient c).choose
  have hρ : 0 < ρ := lt_min (einsteinStationary c).positive (newton_scaled_gradient c).choose_spec.1
  obtain ⟨aOpen, hOpen, opening⟩ :=
    exists_trialOrderedTaylorScale c (newtonOpeningBudget c + M)
  obtain ⟨aTaylor, hTaylor, taylor⟩ := exists_trialOrderedTaylorScale c (K * T ^ 7)
  have hRadius : ContinuousAt (fun a : ℝ => K * (4 * Real.sqrt (c.mass * a))) 0 := by fun_prop
  have hDilation : ContinuousAt (fun a : ℝ => 3 * Real.sqrt (c.mass * (2 * a))) 0 := by fun_prop
  have hSaturation : ContinuousAt (fun a : ℝ => (c.mass ^ 3 / 230400) * a ^ 3) 0 := by fun_prop
  have hNear : ∀ᶠ a : ℝ in 𝓝 0,
      K * (4 * Real.sqrt (c.mass * a)) < K * r ∧
        3 * Real.sqrt (c.mass * (2 * a)) < ρ ∧ (c.mass ^ 3 / 230400) * a ^ 3 < 1 := by
    filter_upwards [hRadius.eventually_lt_const (by simpa using mul_pos hK hr),
      hDilation.eventually_lt_const (by simpa using hρ),
      hSaturation.eventually_lt_const (show (c.mass ^ 3 / 230400) * (0 : ℝ) ^ 3 < 1 by norm_num)]
      with a hRad hDil hSat
    exact ⟨hRad, hDil, hSat⟩
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨min 1 (min aOpen (min aTaylor (δ / 2))), ?_, ?_⟩
  · exact lt_min zero_lt_one (lt_min hOpen (lt_min hTaylor (half_pos hδ)))
  intro a ha x W m A b L C₀ P hP t
  have hCaps := ha.2
  simp only [le_min_iff] at hCaps
  obtain ⟨ha₁, haOpen, haTaylor, haNear⟩ := hCaps
  obtain ⟨hRad, hDil, hSat⟩ := near (show dist a 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha.1]
    exact haNear.trans_lt (half_lt_self hδ))
  have hOpening := opening ⟨ha.1, haOpen⟩ P hP
  have hOpenTerm : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) (Real.sqrt_nonneg a)).trans hOpening
  have hWeak : M * Real.sqrt a ≤ 1 :=
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (newtonOpeningBudget_pos c).le)
      (Real.sqrt_nonneg a)).trans hOpening).trans (min_le_left _ _)
  have hTaylorTerm := (taylor ⟨ha.1, haTaylor⟩ P hP).trans (min_le_right 1 P.b₀)
  have ht : t = T * Real.sqrt a := by
    dsimp [t, T]
    rw [Real.sqrt_mul (planck_pos c).le, mul_assoc]
  have hSqrtPow : (Real.sqrt a) ^ 6 = a ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt ha.1.le]
  have hBalance : K * t ^ 7 ≤ P.b₀ * a ^ 3 := by
    calc
      K * t ^ 7 = (K * T ^ 7 * Real.sqrt a) * (Real.sqrt a) ^ 6 := by
        rw [ht]
        ring
      _ = (K * T ^ 7 * Real.sqrt a) * a ^ 3 := by rw [hSqrtPow]
      _ ≤ P.b₀ * a ^ 3 := mul_le_mul_of_nonneg_right hTaylorTerm (pow_nonneg ha.1.le 3)
  refine ⟨ha₁, hOpenTerm, hDil, (lt_of_mul_lt_mul_left hRad hK.le).le, hBalance, ?_, hWeak⟩
  rw [hP.b₀_eq]
  exact hSat.le

end QG.Scalar.Laboratory
