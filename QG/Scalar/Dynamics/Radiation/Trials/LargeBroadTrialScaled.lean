import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Shares.BroadHighSteps

/-! Entry and low-clock bounds on scaled labels and their affine perturbations. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel
open QG.Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Geometry (lower_X x_add x_smul xNorm_add_le xNorm_nonneg xNorm_smul)
open private BroadEntry.restrict from QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- Entry bounds persist under an eventual contraction of the label. -/
theorem BroadEntry.unit_smul {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadEntry c L b x) {t : ℕ → ℝ} (ht : ∀ᶠ n in atTop, |t n| ≤ 1) :
    BroadEntry c L b (fun n => t n • x n) := by
  have hBudget : ∀ᶠ n in atTop, |t n| * |b n| ≤ |b n| :=
    ht.mono fun n hn => mul_le_of_le_one_left (abs_nonneg (b n)) hn
  obtain ⟨K, hK, hIntervals⟩ := h.intervals
  refine ⟨broad_input_mono (broad_input_smul h.input t) hBudget, ⟨K, hK, ?_⟩⟩
  filter_upwards [ht, hIntervals] with n hn hBound lo hi hlo hhi hRange hWidth
  let S := legEnergy c ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have hEnergy : toEnergy c (t n • x n) = t n • toEnergy c (x n) := by
    funext k
    exact smul_comm (Real.sqrt (c.hbar * ‖k‖)) (t n) (x n k)
  have hIndicator : S.indicator (t n • toEnergy c (x n)) = t n • S.indicator (toEnergy c (x n)) :=
    Set.indicator_const_smul S (t n) (toEnergy c (x n))
  change normAmp (S.indicator (toEnergy c (t n • x n))) ≤ _
  rw [hEnergy, hIndicator, normAmp_real_smul (t n) (BroadEntry.restrict h n hS)]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hn).trans
    (hBound lo hi hlo hhi hRange hWidth)

/-- A small incident clock remains small near the origin of every smooth
affine perturbation, with a neighborhood that may depend on the date and direction. -/
theorem broad_trial_low_near {c : Constants} {W : Windows} {L : ℕ → ℝ} {x : ℕ → Amp}
    (h : BroadLowClock c W L x) (hx : ∀ n, SmoothEnergy (toEnergy c (x n))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v : Amp, SmoothEnergy v → ∀ᶠ r : ℝ in 𝓝 0,
      let y := toEnergy c (x n) + r • v
      xNorm 0 y ^ 2 ≤ 1 ∧ xNorm 1 y ^ 2 * (1 + (W.stage ((L n)^5) : ℝ)) ≤ ε := by
  let clock (n : ℕ) : ℝ := 1 + (W.stage ((L n)^5) : ℝ)
  have hSmall : ∀ᶠ n in atTop, xNorm 1 (toEnergy c (x n))^2 * clock n < min 1 ε :=
    h.eventually_lt_const (lt_min zero_lt_one hε)
  filter_upwards [hSmall] with n hn v hv
  let u := toEnergy c (x n)
  let upper (r : ℝ) := (xNorm 1 u + |r| * xNorm 1 v)^2 * clock n
  have hClock : 1 ≤ clock n := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hUpper : Continuous upper :=
    ((continuous_const.add (continuous_abs.mul continuous_const)).pow 2).mul continuous_const
  have hAt : upper 0 < min 1 ε := by
    simpa only [upper, u, abs_zero, zero_mul, add_zero] using hn
  filter_upwards [hUpper.continuousAt.eventually_lt continuousAt_const hAt] with r hr
  let y := u + r • v
  have hy : X 1 y := x_add (hx n 1) (x_smul r (hv 1))
  have hNorm : xNorm 1 y ≤ xNorm 1 u + |r| * xNorm 1 v := by
    rw [← xNorm_smul r (hv 1)]
    exact xNorm_add_le (hx n 1) (x_smul r (hv 1))
  have hBound : xNorm 1 y ^ 2 * clock n ≤ min 1 ε :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (xNorm_nonneg 1 y) hNorm 2)
      (zero_le_one.trans hClock)).trans hr.le
  have hZero : xNorm 0 y ^ 2 ≤ xNorm 1 y ^ 2 :=
    pow_le_pow_left₀ (xNorm_nonneg 0 y) (lower_X (Nat.zero_le 1) hy).2 2
  exact ⟨hZero.trans ((le_mul_of_one_le_right (sq_nonneg _) hClock).trans
    (hBound.trans (min_le_left _ _))), hBound.trans (min_le_right _ _)⟩

end QG.Scalar.Dynamics.Radiation
