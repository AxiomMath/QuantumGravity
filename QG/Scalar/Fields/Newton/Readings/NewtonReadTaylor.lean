import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Taylor estimates for smooth readings of finitely many additive coordinates. -/

noncomputable section

open Metric Set
open scoped ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

private theorem read_iteratedDeriv_line {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x v : Fin d → ℝ) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ i f (x + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hShift : ContDiff ℝ ∞ (fun z => f (x + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv i ((fun z => f (x + z)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hShift t (by simp),
    iteratedFDeriv_comp_add_left]
  simp [L]

/-- Bound the Taylor coefficients at a bounded centre and the error at
every endpoint whose reading is bounded. A single constant works for both. -/
theorem newton_read_taylor {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ x, ‖x‖ ≤ R →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C) ∧
        ∀ y, |f y| ≤ B →
          |f y - ∑ i ∈ Finset.range (n+1),
            iteratedFDeriv ℝ i f x (fun _ => y-x) / (i.factorial : ℝ)| ≤
              C * ‖y-x‖^(n+1) := by
  have hCompact (i : ℕ) :
      ∃ A : ℝ, ∀ x : Fin d → ℝ, ‖x‖ ≤ R+1 → ‖iteratedFDeriv ℝ i f x‖ ≤ A := by
    have hcont := (hf.continuous_iteratedFDeriv (m := i) (by simp)).norm
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (R+1)).bddAbove_image
      hcont.continuousOn
    exact ⟨A, fun x hx => hA (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx))⟩
  choose A hA using hCompact
  have hA₀ (i : ℕ) : 0 ≤ A i :=
    (norm_nonneg _).trans (hA i 0 (by simpa only [norm_zero] using add_nonneg hR zero_le_one))
  let M := 1 + ∑ i ∈ Finset.range (n+2), A i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hA₀ i)
  have hM₀ := zero_le_one.trans hM
  have hJet (i : ℕ) (hi : i ≤ n+1) {x : Fin d → ℝ} (hx : ‖x‖ ≤ R+1) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ M := calc
    _ ≤ A i := hA i x hx
    _ ≤ ∑ j ∈ Finset.range (n+2), A j := Finset.single_le_sum
      (fun j _ => hA₀ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    _ ≤ M := le_add_of_nonneg_left zero_le_one
  have hTerm (i : ℕ) (hi : i ≤ n+1) {x : Fin d → ℝ} (hx : ‖x‖ ≤ R+1) (v : Fin d → ℝ) :
      |iteratedFDeriv ℝ i f x (fun _ => v) / (i.factorial : ℝ)| ≤ M * ‖v‖^i := by
    have hFact : (1 : ℝ) ≤ i.factorial := by exact_mod_cast Nat.one_le_of_lt i.factorial_pos
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg i.factorial : 0 ≤ (i.factorial : ℝ))]
    apply (div_le_self (abs_nonneg _) hFact).trans
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i f x‖ * ‖v‖^i := by
        simpa using (iteratedFDeriv ℝ i f x).le_opNorm (fun _ => v)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hJet i hi hx) (pow_nonneg (norm_nonneg _) _)
  let C := B + (n+1 : ℝ) * M
  have hCM : M ≤ C := (le_mul_of_one_le_left hM₀
    (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans (le_add_of_nonneg_left hB)
  refine ⟨C, hM.trans hCM, ?_⟩
  intro x hx
  have hx₁ : ‖x‖ ≤ R+1 := hx.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨fun i hi => (hJet i (hi.trans (Nat.le_succ _)) hx₁).trans hCM, ?_⟩
  intro y hy
  let v := y - x
  let p (i : ℕ) := iteratedFDeriv ℝ i f x (fun _ => v) / (i.factorial : ℝ)
  change |f y - ∑ i ∈ Finset.range (n+1), p i| ≤ C * ‖v‖^(n+1)
  by_cases hNear : ‖v‖ ≤ 1
  · let g (t : ℝ) := f (x + t • v)
    have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hPoly : taylorWithinEval g n (uIcc (0 : ℝ) 1) 0 1 = ∑ i ∈ Finset.range (n+1), p i := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
        (hg.contDiffAt.of_le (by simp)) left_mem_uIcc, read_iteratedDeriv_line hf]
      simp [p, div_eq_mul_inv, mul_comm]
    have hg' : ContDiff ℝ (n+1) g := hg.of_le (by simp)
    obtain ⟨t, ht, hRem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
      (show (0 : ℝ) ≠ 1 from zero_ne_one) hg'.contDiffOn
    have hyEq : g 1 = f y := by simp [g, v]
    rw [hyEq, hPoly, read_iteratedDeriv_line hf, sub_zero, one_pow, mul_one] at hRem
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by rwa [uIoo_of_le zero_le_one] at ht
    have hv : ‖t • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht'.1.le]
      exact (mul_le_mul_of_nonneg_left hNear ht'.1.le).trans (by simpa using ht'.2.le)
    have hs : ‖x + t • v‖ ≤ R+1 := (norm_add_le _ _).trans (add_le_add hx hv)
    rw [hRem]
    exact (hTerm (n+1) le_rfl hs v).trans
      (mul_le_mul_of_nonneg_right hCM (pow_nonneg (norm_nonneg _) _))
  · have hv₁ : 1 ≤ ‖v‖ := (lt_of_not_ge hNear).le
    have hPow := one_le_pow₀ hv₁ (n := n+1)
    have hSum : |∑ i ∈ Finset.range (n+1), p i| ≤ (n+1 : ℝ) * M * ‖v‖^(n+1) := calc
      _ ≤ ∑ i ∈ Finset.range (n+1), |p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (n+1), M * ‖v‖^(n+1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n+1 := (Finset.mem_range.mp hi).le
        exact (hTerm i hi' hx₁ v).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv₁ hi') hM₀)
      _ = _ := by simp [mul_assoc]
    calc
      _ ≤ |f y| + |∑ i ∈ Finset.range (n+1), p i| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (f y) (∑ i ∈ Finset.range (n+1), p i)
      _ ≤ B * ‖v‖^(n+1) + (n+1 : ℝ) * M * ‖v‖^(n+1) :=
        add_le_add (hy.trans (le_mul_of_one_le_right hB hPow)) hSum
      _ = _ := (add_mul ..).symm

end QG.Scalar.Fields
