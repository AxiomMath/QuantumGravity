import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds
import QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadActiveClock
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadClockFloor

/-! The clock split for a bounded orbit entry. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private orbit_moment_bounds from QG.Scalar.Dynamics.Einstein.Transport.OrbitEntryLabels

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A vanishing zeroth clock gives the low-clock test and decay at every
fixed order. Otherwise a strict subsequence retains a positive clock and
both energy floors. -/
theorem orbit_clock_split {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hW : TrialOnsets W) (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x) :
    (BroadLowClock c W L x ∧ ∀ m, Tendsto (fun n => xNorm m (toEnergy c (x n))) atTop (𝓝 0)) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      let l := L (φ n)
      let E := xNorm 0 (toEnergy c (x (φ n)))^2
      let s := (W.stage (l^5) : ℝ)
      ε ≤ E * (1 + s)^2 ∧ s^(-(6 : ℝ)) < E ∧ l^(99/100 : ℝ) ≤ l * E := by
  let y (n : ℕ) := toEnergy c (x n)
  let A (n : ℕ) : ℝ := 1 + (W.stage ((L n)^5) : ℝ)
  let clock (n : ℕ) := xNorm 0 (y n)^2 * (A n)^2
  by_cases hClock : Tendsto clock atTop (𝓝 0)
  · have hA (n : ℕ) : 1 ≤ A n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨hFit, _, _⟩ := orbit_entry_labels W hL hx
    have hBound (m : ℕ) : ∃ B : ℝ, ∀ n, xNorm m (y n) ≤ B := by
      obtain ⟨D, _, hD⟩ := orbit_moment_bounds (orbit_bounded_input hx) (m+1)
      exact ⟨Real.sqrt c.hbar * D, fun n =>
        (newton_energy_label c m (hx.input.valid n) (hx.input.weighted n (m+1))).2.trans
          (mul_le_mul_of_nonneg_left (hD n) (Real.sqrt_nonneg _))⟩
    have hRoot : Tendsto (fun n => Real.sqrt (clock n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hClock
    have hProduct : Tendsto (fun n => xNorm 0 (y n) * A n) atTop (𝓝 0) := by
      refine hRoot.congr fun n => ?_
      rw [show clock n = (xNorm 0 (y n) * A n)^2 by rw [mul_pow],
        Real.sqrt_sq (mul_nonneg (xNorm_nonneg 0 (y n)) (zero_le_one.trans (hA n)))]
    have hZero : Tendsto (fun n => normAmp (y n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hProduct
      rw [← xNorm_zero_eq_normAmp]
      exact le_mul_of_one_le_right (xNorm_nonneg 0 (y n)) (hA n)
    refine Or.inl ⟨?_, xNorm_tendsto_zero_of_normAmp hFit.smooth hBound hZero⟩
    obtain ⟨B, hB⟩ := hBound 2
    have hUpper : Tendsto (fun n => B * (xNorm 0 (y n) * A n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hProduct.const_mul B
    change Tendsto (fun n => xNorm 1 (y n)^2 * A n) atTop (𝓝 0)
    refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (zero_le_one.trans (hA n))) (fun n => ?_) hUpper
    have hInterp := broad_xNorm_one_sq_le (hFit.smooth n)
    rw [← xNorm_zero_eq_normAmp] at hInterp
    calc
      _ ≤ (xNorm 0 (y n) * B) * A n := mul_le_mul_of_nonneg_right
        (hInterp.trans (mul_le_mul_of_nonneg_left (hB n) (xNorm_nonneg 0 (y n))))
        (zero_le_one.trans (hA n))
      _ = _ := by ring
  · have hFreq : ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ε ≤ clock n := by
      by_contra hNo
      apply hClock
      refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall fun n =>
        hε.trans_le (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ?_⟩
      intro ε hε
      exact (not_frequently.mp fun hFrequent => hNo ⟨ε, hε, hFrequent⟩).mono fun _ hn => lt_of_not_ge hn
    obtain ⟨ε, hε, hFreq⟩ := hFreq
    obtain ⟨φ, hφ, hLower⟩ := extraction_of_frequently_atTop hFreq
    have hLφ := hL.comp hφ.tendsto_atTop
    have hFloors := broad_clock_floor hW (L := L ∘ φ) (e := fun n => xNorm 0 (y (φ n))^2)
      hLφ hε (Eventually.of_forall hLower)
    refine Or.inr ⟨φ, hφ, ε, hε, ?_⟩
    filter_upwards [hFloors, hLφ.eventually_ge_atTop (1 : ℝ),
      ((broad_share_stage_top W).comp hLφ).eventually_gt_atTop 0] with n hFloor hn hShare
    have hStage : broadShareStage W (L (φ n)) ≤ (W.stage ((L (φ n))^5) : ℝ) := by
      unfold broadShareStage
      exact_mod_cast W.increasing (show (L (φ n))^(98/100 : ℝ) ≤ (L (φ n))^5 by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    exact ⟨hLower n, (Real.rpow_le_rpow_of_nonpos hShare hStage (by norm_num)).trans_lt hFloor.1, hFloor.2⟩

end QG.Scalar.Dynamics.Einstein
