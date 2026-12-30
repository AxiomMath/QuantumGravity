import QG.Canonical.BlackHoles.TrialFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! The global proper clock of a smooth positive bounded mass profile. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace QG.Scalar.Barriers

/-- The clock is measured from physical time zero. -/
def trialClock (m : ℝ → ℝ) (z : ℝ) : ℝ := ∫ t in 0..z, (m t)⁻¹

@[simp] theorem trialClock_zero (m : ℝ → ℝ) : trialClock m 0 = 0 := by
  simp [trialClock]

theorem trialClock_deriv {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ z, 0 < m z) (z : ℝ) :
    HasDerivAt (trialClock m) (m z)⁻¹ z := by
  have h := hm.inv₀ (fun z => (hpos z).ne')
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 z)
    (h.stronglyMeasurableAtFilter volume (𝓝 z)) h.continuousAt

theorem trialClock_smooth {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hpos : ∀ z, 0 < m z) :
    ContDiff ℝ ∞ (trialClock m) := by
  have hd := trialClock_deriv hm.continuous hpos
  apply contDiff_infty.mpr
  intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt)
  | succ n =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv,
      show deriv (trialClock m) = fun z => (m z)⁻¹ from funext fun z => (hd z).deriv]
    exact ⟨fun z => (hd z).differentiableAt, by simp,
      (hm.of_le (by simp)).inv (fun z => (hpos z).ne')⟩

theorem trialClock_increment {m : ℝ → ℝ} (hm : Continuous m) (hpos : ∀ z, 0 < m z)
    {A a b : ℝ} (hab : a ≤ b) (hcap : ∀ z ∈ Icc a b, m z ≤ A) :
    (b-a)/A ≤ trialClock m b - trialClock m a := by
  have hf := hm.inv₀ (fun z => (hpos z).ne')
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => trialClock_deriv hm hpos z) (hf.intervalIntegrable a b)]
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (g := fun z => (m z)⁻¹) (f := fun _ => A⁻¹)
    intervalIntegrable_const (hf.intervalIntegrable a b)
    (fun z hz => inv_anti₀ (hpos z) (hcap z hz))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using h

/-- The inverse clock exists globally with no lower bound on the mass.
An upper bound ensures that the clock is unbounded in both directions. -/
theorem trialClock_inverse_exists {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hpos : ∀ z, 0 < m z) {A : ℝ} (hcap : ∀ z, m z ≤ A) :
    ∃ t : ℝ → ℝ, ContDiff ℝ ∞ t ∧ StrictMono t ∧
      Function.LeftInverse t (trialClock m) ∧ Function.RightInverse t (trialClock m) ∧
      ∀ s, HasDerivAt t (m (t s)) s := by
  let η := trialClock m
  have hd := trialClock_deriv hm.continuous hpos
  have hs : StrictMono η := strictMono_of_deriv_pos fun z => by
    rw [(hd z).deriv]
    exact inv_pos.mpr (hpos z)
  have hc : Continuous η := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hA := (hpos 0).trans_le (hcap 0)
  have hbound {a b : ℝ} (hab : a ≤ b) : (b-a)/A ≤ η b-η a :=
    trialClock_increment hm.continuous hpos hab fun z _ => hcap z
  have hsurj : Function.Surjective η := fun s => by
    refine mem_range_of_exists_le_of_exists_ge hc ?_ ?_
    · refine ⟨A*min s 0, ?_⟩
      have hb := hbound (mul_nonpos_of_nonneg_of_nonpos hA.le (min_le_right s 0))
      rw [show η 0 = 0 from trialClock_zero m, zero_sub, neg_div,
        mul_div_cancel_left₀ _ hA.ne'] at hb
      linarith only [hb, min_le_left s 0]
    · refine ⟨A*max s 0, ?_⟩
      have hb := hbound (mul_nonneg hA.le (le_max_right s 0))
      rw [show η 0 = 0 from trialClock_zero m, sub_zero, sub_zero,
        mul_div_cancel_left₀ _ hA.ne'] at hb
      exact (le_max_left s 0).trans hb
  let E := hs.orderIsoOfSurjective η hsurj
  let t : ℝ → ℝ := E.symm
  have hL : Function.LeftInverse t η := E.symm_apply_apply
  have hR : Function.RightInverse t η := E.apply_symm_apply
  have ht : ∀ s, HasDerivAt t (m (t s)) s := by
    intro s
    simpa only [inv_inv] using HasDerivAt.of_local_left_inverse
      E.symm.continuous.continuousAt (hd (t s)) (inv_ne_zero (hpos (t s)).ne')
      (Eventually.of_forall hR)
  refine ⟨t, contDiff_infty.mpr ?_, E.symm.strictMono, hL, hR, ht⟩
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr E.symm.continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv,
      show deriv t = m ∘ t from funext fun s => (ht s).deriv]
    exact ⟨fun s => (ht s).differentiableAt, by simp, (hm.of_le (by simp)).comp ih⟩

end QG.Scalar.Barriers
