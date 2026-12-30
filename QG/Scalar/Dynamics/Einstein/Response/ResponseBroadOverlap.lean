import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadPhase
import QG.Scalar.Dynamics.Einstein.MovingFrames.InteriorPrice
import QG.Cutoffs.Trial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Recover the quadratic phase coefficient from a vacuum fit on the broad comparison. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false

private theorem response_phase_distance {q p : ℝ} (h : |q - p| ≤ Real.pi / 2) :
    |q - p| ≤ (Real.pi / 2) * ‖cis q - cis p‖ := by
  have hAdd (a b : ℝ) : cis (a + b) = cis a * cis b := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hRotate : cis (q - p) - 1 = (cis q - cis p) * cis (-p) := by
    rw [sub_mul, ← hAdd, ← hAdd, add_neg_cancel, sub_eq_add_neg q p]
    simp [cis]
  have hUnit : ‖cis (-p)‖ = 1 := Complex.norm_exp_I_mul_ofReal (-p)
  have hIm : |Real.sin (q - p)| ≤ ‖cis q - cis p‖ := calc
    _ = |(cis (q - p) - 1).im| := by simp [cis, Complex.exp_im, Complex.mul_re, Complex.mul_im]
    _ ≤ ‖cis (q - p) - 1‖ := Complex.abs_im_le_norm _
    _ = _ := by rw [hRotate, norm_mul, hUnit, mul_one]
  calc
    |q - p| = (Real.pi / 2) * ((2 / Real.pi) * |q - p|) := by field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * ‖cis q - cis p‖ :=
      mul_le_mul_of_nonneg_left ((Real.mul_abs_le_abs_sin h).trans hIm) (half_pos Real.pi_pos).le

private theorem response_phase_shrinks {L b p : ℕ → ℝ} {d k : ℝ} (hb : SmallSignal L b)
    (hp : Tendsto (fun n => (p n - b n * d) / (b n)^2) atTop (𝓝 k)) :
    Tendsto p atTop (𝓝 0) := by
  let a (n : ℕ) := (p n - b n * d) / (b n)^2
  have ha : Tendsto a atTop (𝓝 k) := hp
  have hb₀ : Tendsto b atTop (𝓝 0) := hb.2.mono_right nhdsWithin_le_nhds
  have hbNe : ∀ᶠ n in atTop, b n ≠ 0 := hb.2.eventually self_mem_nhdsWithin
  have hRestore : Tendsto (fun n => b n * d + (b n)^2 * a n) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
      (hb₀.mul_const d).add ((hb₀.pow 2).mul ha)
  refine hRestore.congr' ?_
  filter_upwards [hbNe] with n hn
  dsimp only [a]
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
  ring

private theorem response_phase_congr {L b p q : ℕ → ℝ} {d k : ℝ} (hb : SmallSignal L b)
    (hSlow : subpower atTop L (fun n => (b n)⁻¹) 0)
    (hp : Tendsto (fun n => (p n - b n * d) / (b n)^2) atTop (𝓝 k))
    (hq : Tendsto q atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, let E := (L n)^(1/2 : ℝ) / L n
      ‖cis (q n) - cis (p n)‖ ≤ E + E) :
    Tendsto (fun n => (q n - b n * d) / (b n)^2) atTop (𝓝 k) := by
  let a (n : ℕ) := (p n - b n * d) / (b n)^2
  have ha : Tendsto a atTop (𝓝 k) := hp
  have hp₀ := response_phase_shrinks hb hp
  have hNear : ∀ᶠ n in atTop, |q n - p n| ≤ Real.pi / 2 := by
    have hAbs : Tendsto (fun n => |q n - p n|) atTop (𝓝 0) := by
      simpa only [sub_zero, abs_zero] using (hq.sub hp₀).abs
    exact hAbs.eventually_le_const (half_pos Real.pi_pos)
  have hRate : Tendsto (fun n => Real.pi * ((b n)⁻¹ * (L n)^(-(1/4) : ℝ))^2) atTop (𝓝 0) := by
    have hDecay := response_subpower_decay hb.1 hSlow (by norm_num : (0 : ℝ) < 1/4)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (hDecay.pow 2).const_mul Real.pi
  have hDifference : Tendsto (fun n => (q n - p n) / (b n)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hRate
    filter_upwards [hNear, hc, hb.1.eventually_gt_atTop (0 : ℝ)] with n hNear hChord hL
    let E := (L n)^(1/2 : ℝ) / L n
    have hAngle : |q n - p n| ≤ Real.pi * E := calc
      _ ≤ (Real.pi / 2) * ‖cis (q n) - cis (p n)‖ := response_phase_distance hNear
      _ ≤ (Real.pi / 2) * (E + E) := mul_le_mul_of_nonneg_left hChord (half_pos Real.pi_pos).le
      _ = _ := by ring
    have hScale : E = (L n)^(-(1/2) : ℝ) := calc
      _ = (L n)^(1/2 : ℝ) / (L n)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hL]; norm_num
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (b n))]
    calc
      _ ≤ Real.pi * E / (b n)^2 := div_le_div_of_nonneg_right hAngle (sq_nonneg _)
      _ = _ := by
        rw [hScale, mul_pow, ← Real.rpow_mul_natCast hL.le, inv_pow,
          show (-(1/4) : ℝ) * (2 : ℕ) = -(1/2) by norm_num]
        ring
  have hSum : Tendsto (fun n => a n + (q n - p n) / (b n)^2) atTop (𝓝 k) := by
    simpa only [add_zero] using ha.add hDifference
  refine hSum.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [a]
  rw [← add_div]
  congr 1
  ring

private theorem response_vacuum_law {c : Constants} (x : Realized c) :
    ∀ᵐ t ∂x.F.energy.law x.o, t ≤ (1 : ℝ) := by
  rw [show x.o = x.F.o from x.Q.vacuum]
  have hz := (graphZero x.F.energy Complex.measurable_ofReal).mp (vacuum_energy x.F)
  filter_upwards [hz] with t ht
  change (t : ℂ) = 0 at ht
  exact (Complex.ofReal_eq_zero.mp ht).trans_le zero_le_one

/-- A fitted phase tending to zero on the vacuum has the same quadratic coefficient
as the broad comparison when the inverse strength is subpower. -/
theorem response_broad_overlap {c : Constants} {x : Realized c}
    {w : Field x} {e : Canonical.Background x} {s : TestsAtMarks} {L b q : ℕ → ℝ}
    (h : ResponseBroadPhase w e s L) (hb : SmallSignal L b)
    (hSlow : subpower atTop L (fun n => (b n)⁻¹) 0) (hq : Tendsto q atTop (𝓝 0))
    (hFit : ∀ᶠ n in atTop,
      ‖quantumResponse w s (L n) (b n) x.o - cis (q n) • x.o‖ ≤ (L n)^(1/2 : ℝ) / L n) :
    Tendsto (fun n => (q n - b n * deriv (classicalResponsePhase e s) 0) / (b n)^2)
      atTop (𝓝 (iteratedDeriv 2 (classicalResponsePhase e s) 0 / 2)) := by
  obtain ⟨p, hp, hBroad⟩ := h b hb hSlow
  have hOne : subpower atTop L (fun _ => 1) 0 := by
    intro ε hε
    filter_upwards [hb.1.eventually_ge_atTop (1 : ℝ)] with n hLn
    simpa only [abs_one, zero_add] using Real.one_le_rpow hLn hε.le
  have hVacNorm : ‖x.o‖ = 1 := QG.Cutoffs.vacuumNorm x.D
  have hBroadVac := hBroad (fun _ => 1) hOne (Eventually.of_forall fun _ => le_rfl)
  apply response_phase_congr hb hSlow hp hq
  filter_upwards [hBroadVac,hFit] with n hBroadVac hFit E
  let u := quantumResponse w s (L n) (b n) x.o
  calc
    _ = ‖cis (q n) • x.o - cis (p n) • x.o‖ := by
      rw [← sub_smul, norm_smul, hVacNorm, mul_one]
    _ ≤ ‖cis (q n) • x.o - u‖ + ‖u - cis (p n) • x.o‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev (cis (q n) • x.o)]
      exact add_le_add hFit (by simpa only [hVacNorm, mul_one] using hBroadVac x.o (response_vacuum_law x))

end QG.Scalar.Fields
