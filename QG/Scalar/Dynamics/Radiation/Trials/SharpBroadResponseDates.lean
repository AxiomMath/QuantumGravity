import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadResponseWeak
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Control of the rotating error from limits at fixed comparison dates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Fields Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

/-- On a signed compact time segment, the fixed-date weak limits give
uniform control after applying the flight derivative at each moving date. -/
theorem broad_response_dates {T : ℝ} {g : ℕ → ℝ → Amp}
    {a b : ℕ → ℝ} {H : ℝ → ↥freeSpace} (hH : Continuous H)
    (ha : ∀ n, |a n| ≤ 1) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hg : ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      X 2 (g n s) ∧ xNorm 2 (g n s) ≤ C * (b n)^2)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc (0:ℝ) T) →
      ∀ t ∈ uIcc (0:ℝ) T, Tendsto s atTop (𝓝 t) →
        Tendsto (fun n => weakNorm (((b (φ n))^2)⁻¹ • newtonPoint (g (φ n) (s n)) -
          a (φ n) • H t)) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) T,
      ‖flightSpeed (T-s) ((((b n)^2)⁻¹ • newtonPoint (g n s) - a n • H s : ↥freeSpace) : Phase)‖ ≤ ε := by
  apply broad_response_weak
  · obtain ⟨C, hC, hSize⟩ := hg
    obtain ⟨K, hK⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hH.continuousOn
    refine ⟨C + max K 0, add_nonneg hC (le_max_right K 0), ?_⟩
    filter_upwards [hb, hSize] with n hn hSize
    intro s hs
    obtain ⟨hy, hNorm⟩ := hSize s hs
    have hPoint : ‖newtonPoint (g n s)‖ ≤ C * (b n)^2 := by
      rw [newton_point_eq hy]
      exact (coordinates_norm_le_xNorm hy).trans hNorm
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · have hInv : 0 ≤ ((b n)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hInv]
      calc
        _ ≤ ((b n)^2)⁻¹ * (C * (b n)^2) := mul_le_mul_of_nonneg_left hPoint hInv
        _ = C := by rw [mul_left_comm, inv_mul_cancel₀ (sq_pos_of_ne_zero hn).ne', mul_one]
    · rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ 1 * ‖H s‖ := mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
        _ = ‖H s‖ := one_mul _
        _ ≤ max K 0 := (hK s hs).trans (le_max_left _ _)
  · intro φ hφ s hs t ht hDate
    let e (n : ℕ) (r : ℝ) :=
      ((b (φ n))^2)⁻¹ • newtonPoint (g (φ n) (s n)) - a (φ n) • H r
    change Tendsto (fun n => weakNorm (e n (s n))) atTop (𝓝 0)
    have hFixed : Tendsto (fun n => weakNorm (e n t)) atTop (𝓝 0) :=
      h φ hφ s hs t ht hDate
    have hImage := (weakHilbert.continuous.comp hH).continuousAt.tendsto.comp hDate
    have hShift : Tendsto (fun n => ‖weakHilbert (H t - H (s n))‖) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, map_sub, sub_self, norm_zero] using
        ((tendsto_const_nhds (x := weakHilbert (H t))).sub hImage).norm
    have hUpper (n : ℕ) :
        weakNorm (e n (s n)) ≤ weakNorm (e n t) + ‖weakHilbert (H t - H (s n))‖ := by
      have he : e n (s n) = e n t + a (φ n) • (H t - H (s n)) := by
        dsimp only [e]
        rw [smul_sub]
        abel
      change ‖weakHilbert (e n (s n))‖ ≤ ‖weakHilbert (e n t)‖ + ‖weakHilbert (H t - H (s n))‖
      rw [he, map_add, map_smul]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (ha (φ n)) (norm_nonneg _)).trans_eq (one_mul _)
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall hUpper) ?_
    simpa only [add_zero] using hFixed.add hShift

end QG.Scalar.Dynamics.Radiation
