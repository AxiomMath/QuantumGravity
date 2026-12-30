import QG.Scalar.Scattering.Delay.FieldPositionClose

/-! Strict energy transfer for the Fourier shifts of a single relative position multiplier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Boson Scattering Canonical.RadialDelay
open private toShell from QG.Canonical.RadialDelay
open private delayToShellEquiv delayToShell_inner from QG.Scalar.Scattering.Delay.DelaySectorFourier
open private fieldPositionPairArgument fieldPosition_toShell_sub
  from QG.Scalar.Scattering.Delay.FieldPositionClose
open private pairFourier_density from QG.Scalar.Scattering.Delay.FieldPairFourier

set_option autoImplicit false

private theorem energy_sub_le (c : Constants) {n : ℕ} (k d : Shell n) :
    |(freeTotal c.hbar k).1 - (freeTotal c.hbar (k - d)).1| ≤ c.hbar * ∑ j, ‖d j‖ := by
  simp only [freeTotal_time, ← Finset.sum_sub_distrib, ← mul_sub, Pi.sub_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_pos c.quantum]
  apply mul_le_mul_of_nonneg_left _ c.quantum.le
  simpa only [sub_sub_cancel] using abs_norm_sub_norm_le (k j) (k j - d j)

private theorem sum_norm_single {n : ℕ} (i : Fin n) (a : Space3) :
    (∑ k : Fin n, ‖(Pi.single i a : Shell n) k‖) = ‖a‖ := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, norm_zero]

/-- The actual adjoint of the relative position argument shifts total free
energy by strictly less than the prescribed width, uniformly in the occupation. -/
theorem pair_energy_shift (c : Constants) (g : Bump) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ D : ℝ in atTop, ∀ (n : ℕ) (i j : Fin n),
      ∃ S : Space3 → Position n, Measurable S ∧
        (∀ r z, ⟪S r, z⟫_ℝ = ⟪r, fieldPositionPairArgument c D i j z⟫_ℝ) ∧
        ∀ r, pairFourier_density g r ≠ 0 → ∀ z,
          |(freeTotal c.hbar (toShell z)).1 -
            (freeTotal c.hbar (toShell (z - S r))).1| < w := by
  have hCompact : HasCompactSupport (pairFourier_density g : Space3 → ℂ) := by
    rw [pairFourier_density, SchwartzMap.fourier_coe]
    exact g.frequency
  obtain ⟨R, hR⟩ := hCompact.isCompact.isBounded.subset_closedBall (0 : Space3)
  let C := c.hbar * (2 * ((2 * Real.pi / c.length) * max R 0))
  have hLength : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hC : 0 ≤ C := by
    have hQuantum := c.quantum
    dsimp only [C]
    positivity
  filter_upwards [eventually_gt_atTop (C / w)] with D hD n i j
  have hDpos : 0 < D := (div_nonneg hC hw.le).trans_lt hD
  have hWidth : C / D < w := by
    apply (div_lt_iff₀ hDpos).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hw).mp hD
  let s := 2 * Real.pi / (c.length * D)
  have hs : 0 ≤ s :=
    (div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hLength hDpos)).le
  let q (r : Space3) := (Pi.single i (s • r) : Shell n) - (Pi.single j (s • r) : Shell n)
  let S (r : Space3) : Position n := (delayToShellEquiv n).symm (q r)
  have hq : Measurable q := by
    have hsingle (k : Fin n) : Measurable (fun r : Space3 => (Pi.single k (s • r) : Shell n)) := by
      apply Measurable.of_eval
      intro l
      by_cases hl : l = k
      · subst l
        simp only [Pi.single_eq_same]
        exact measurable_id.const_smul s
      · simpa only [Pi.single_eq_of_ne hl] using
          (measurable_const : Measurable fun _ : Space3 => (0 : Space3))
    exact (hsingle i).sub (hsingle j)
  have hS (r : Space3) : toShell (S r) = q r := (delayToShellEquiv n).apply_symm_apply (q r)
  refine ⟨S, (delayToShellEquiv n).symm.measurable.comp hq, ?_, ?_⟩
  · intro r z
    have hsingle (k : Fin n) : (∑ l, ⟪(Pi.single k (s • r) : Shell n) l, toShell z l⟫_ℝ) =
        s * ⟪r, toShell z k⟫_ℝ := by
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
      · simp only [Pi.single_eq_same, real_inner_smul_left]
      · intro l _ hl
        simp only [Pi.single_eq_of_ne hl, inner_zero_left]
    rw [delayToShell_inner, hS]
    change (∑ k, ⟪q r k, toShell z k⟫_ℝ) = ⟪r, s • (toShell z i - toShell z j)⟫_ℝ
    simp only [q, Pi.sub_apply, inner_sub_left, Finset.sum_sub_distrib, hsingle,
      real_inner_smul_right, inner_sub_right, mul_sub]
  · intro r hr z
    have hRadial : ‖r‖ ≤ R := by
      have h := hR (subset_closure (Function.mem_support.mpr hr))
      simpa only [Metric.mem_closedBall, dist_zero_right] using h
    have hqBound : (∑ k, ‖q r k‖) ≤ 2 * ‖s • r‖ := by
      calc
        _ ≤ ∑ k : Fin n, (‖(Pi.single i (s • r) : Shell n) k‖ +
            ‖(Pi.single j (s • r) : Shell n) k‖) :=
          Finset.sum_le_sum fun k _ => norm_sub_le _ _
        _ = _ := by rw [Finset.sum_add_distrib, sum_norm_single, sum_norm_single, two_mul]
    rw [fieldPosition_toShell_sub, hS]
    calc
      _ ≤ c.hbar * ∑ k, ‖q r k‖ := energy_sub_le c (toShell z) (q r)
      _ ≤ c.hbar * (2 * ‖s • r‖) := mul_le_mul_of_nonneg_left hqBound c.quantum.le
      _ ≤ c.hbar * (2 * (s * max R 0)) := by
        rw [norm_smul, Real.norm_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hRadial.trans (le_max_left _ _)) hs) (by norm_num))
          c.quantum.le
      _ = C / D := by
        dsimp only [C, s]
        rw [← div_div]
        ring
      _ < w := hWidth

end QG.Scalar.Integration.RegisteredNearby
