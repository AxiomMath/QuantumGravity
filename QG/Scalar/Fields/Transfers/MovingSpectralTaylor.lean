import QG.Scalar.Fields.Transfers.FittedCore
import QG.Spectral.Powers
import Mathlib.Analysis.Calculus.Taylor

/-! A Taylor estimate for the smooth gates of a marked wait in the original
spectral representation. The remainder is controlled by the centered
third graph column, including in a commuting output graph. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

private theorem scalar_gate_second_remainder (χ : ℝ → ℝ) (M : ℝ)
    (hχ : ContDiff ℝ 3 χ) (hM : ∀ t, |iteratedDeriv 3 χ t| ≤ M) (a b : ℝ) :
    |χ b - (χ a + deriv χ a * (b-a) + (iteratedDeriv 2 χ a / 2) * (b-a)^2)| ≤
      M / 6 * |b-a|^3 := by
  by_cases hab : a = b
  · subst b
    simp
  obtain ⟨z, -, hz⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) (x₀ := a) (x := b) hab
      (by exact hχ.contDiffOn)
  have hwithin (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n χ (uIcc a b) a = iteratedDeriv n χ a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab)
      (hχ.contDiffAt.of_le (by exact_mod_cast hn)) left_mem_uIcc
  have hpoly : taylorWithinEval χ 2 (uIcc a b) a b =
      χ a + deriv χ a * (b-a) + (iteratedDeriv 2 χ a / 2) * (b-a)^2 := by
    rw [taylorWithinEval_succ χ 1, taylorWithinEval_succ χ 0, taylor_within_zero_eval,
      hwithin 1 (by decide), hwithin 2 (by decide)]
    simp only [iteratedDeriv_one, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_zero, one_mul, smul_eq_mul]
    ring
  rw [← hpoly, hz, abs_div, abs_mul, abs_pow]
  norm_num [Nat.factorial]
  nlinarith [mul_le_mul_of_nonneg_right (hM z) (pow_nonneg (abs_nonneg (b-a)) 3)]

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

/-- A bounded smooth gate of a real multiplier has a two-sided quadratic
expansion about any center. The output of its remainder is bounded in the
same carrier by the centered third spectral column. A real scale can be
included in the multiplier before centering. -/
theorem moving_spectral_gate_taylor (A : Spectral H X) {t : X → ℝ} (ht : Measurable t)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (hχb : IsBoundedBorel (fun x => (χ (t x) : ℂ)))
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ a, |iteratedDeriv 3 χ a| ≤ M) (a : ℝ)
    {w : X → ℂ} (hw : Measurable w) {v u₁ u₂ u₃ z₃ : H.E} :
    let d (x : X) := ((t x - a : ℝ) : ℂ)
    Graph (A.mult d) v u₁ → Graph (A.mult (d ^ 2)) v u₂ →
    Graph (A.mult (d ^ 3)) v u₃ → Graph (A.mult w) u₃ z₃ →
    ∃ z, Graph (A.mult w)
      (A.bounded (fun x => (χ (t x) : ℂ)) v -
        ((χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ +
          ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂)) z ∧
      ‖z‖ ≤ (M / 6) * ‖z₃‖ := by
  dsimp only
  let d (x : X) := ((t x - a : ℝ) : ℂ)
  let g (x : X) := (χ (t x) : ℂ)
  let P (x : X) := (χ a : ℂ) + ((deriv χ a : ℝ) : ℂ) * d x +
    ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) * d x ^ 2
  let q : X → ℂ := (g - P) / d ^ 3
  have hd : Measurable d := (ht.sub_const a).complex_ofReal
  have hg : Measurable g := hχb.1
  have hP : Measurable P :=
    (measurable_const.add (measurable_const.mul hd)).add
      (measurable_const.mul (hd.pow_const 2))
  have hqb (x : X) : ‖q x‖ ≤ M / 6 := by
    have he : ‖g x - P x‖ ≤ (M / 6) * ‖d x‖ ^ 3 := by
      have hc : g x - P x =
          ((χ (t x) - (χ a + deriv χ a * (t x-a) +
            (iteratedDeriv 2 χ a / 2) * (t x-a)^2) : ℝ) : ℂ) := by
        simp only [g, P, d, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
      rw [hc, show ‖d x‖ = |t x-a| from Complex.norm_real _ |>.trans (Real.norm_eq_abs _),
        Complex.norm_real, Real.norm_eq_abs]
      exact scalar_gate_second_remainder χ M hχ hM a (t x)
    change ‖(g x - P x) / d x ^ 3‖ ≤ M / 6
    rw [norm_div, norm_pow]
    by_cases hz : d x = 0
    · simpa [hz] using (div_nonneg hM₀ (by norm_num) : 0 ≤ M / 6)
    · exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz) _)).mpr he
  have hq : IsBoundedBorel q := ⟨(hg.sub hP).div (hd.pow_const 3), M / 6, hqb⟩
  have hfactor : q * d ^ 3 = g - P := by
    ext x
    change (g x - P x) / d x ^ 3 * d x ^ 3 = g x - P x
    by_cases hz : d x = 0
    · have hta : t x = a := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hz)
      simp [g, P, hz, hta]
    · exact div_mul_cancel₀ _ (pow_ne_zero _ hz)
  intro h₁ h₂ h₃ hz₃
  have hp₁ := graphSmul hd h₁ ((deriv χ a : ℝ) : ℂ)
  have hp₂ := graphSmul (hd.pow_const 2) h₂ ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ)
  have hp : Graph (A.mult P) v
      ((χ a : ℂ) • v + ((deriv χ a : ℝ) : ℂ) • u₁ + ((iteratedDeriv 2 χ a / 2 : ℝ) : ℂ) • u₂) :=
    graphAdd (measurable_const.add (measurable_const.mul hd)) (measurable_const.mul (hd.pow_const 2))
      (graphAdd measurable_const (measurable_const.mul hd) (graphConst A v (χ a : ℂ)) hp₁) hp₂
  have hqv := boundedAfterGraph (hd.pow_const 3) hq h₃
  change Graph (A.mult (q * d ^ 3)) v (A.bounded q u₃) at hqv
  rw [hfactor] at hqv
  have hsum := graphAdd (hg.sub hP) hP hqv hp
  rw [sub_add_cancel g P] at hsum
  have he := graphUnique (graphBounded A hχb v) hsum
  rw [he, add_sub_cancel_right]
  refine ⟨_, boundedPreserves hw hq hz₃, ((A.bounded q).le_opNorm z₃).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (boundedNorm A hq (div_nonneg hM₀ (by norm_num))
    hqb) (norm_nonneg _)

section Schedule

open ScalarModel.BH
open private chi_borel from QG.Scalar.Fields.Transfers.FittedCore

/-- The actual dyadic mass gate has a centered quadratic expansion in
every free-energy graph, with a constant uniform in the center,
occupation, and output graph order. -/
theorem moving_schedule_gate_taylor {c : Constants} (x : Realized c)
    (s : Schedule) (j : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ a p : ℝ, ∀ v u₁ u₂ u₃ z₃ : x.H.E,
      let A := x.F.energy
      let d (e : ℝ) := ((e / c.mass - a : ℝ) : ℂ)
      Graph (A.mult d) v u₁ → Graph (A.mult (d ^ 2)) v u₂ →
      Graph (A.mult (d ^ 3)) v u₃ → Graph (A.power p) u₃ z₃ →
      ∃ z, Graph (A.power p)
        (freeWindow x (s.χ j) v - ((s.χ j a : ℂ) • v +
          ((deriv (s.χ j) a : ℝ) : ℂ) • u₁ +
          ((iteratedDeriv 2 (s.χ j) a / 2 : ℝ) : ℂ) • u₂)) z ∧
        ‖z‖ ≤ (M / 6) * ‖z₃‖ := by
  have hχ := (s.support j).1
  have hs : HasCompactSupport (s.χ j) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (s.support j).2.1
  have hs₃ : HasCompactSupport (iteratedDeriv 3 (s.χ j)) := by
    simpa only [iteratedDeriv_succ', iteratedDeriv_zero] using hs.deriv.deriv.deriv
  obtain ⟨M, hM⟩ := ((hχ 3).continuous_iteratedDeriv 3 (le_refl _)).bounded_above_of_compact_support hs₃
  refine ⟨max M 0, le_max_right _ _, fun a p v u₁ u₂ u₃ z₃ => ?_⟩
  apply moving_spectral_gate_taylor x.F.energy (measurable_id.div_const c.mass)
    (hχ 3) (chi_borel c s j) (le_max_right M 0)
    (fun t => (by simpa only [Real.norm_eq_abs] using (hM t).trans (le_max_left M 0))) a
    (powerMeas p)

end Schedule

end QG.Scalar.Fields
