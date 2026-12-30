import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Summable row and column costs for the varying-band commutator. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Spectral

/-- Entry bound for one band of the normalized commutator at cutoff level `R`. -/
def bandCost (B L : ℕ → ℝ) (ω : ℕ → ℕ → ℝ) (p R k : ℕ) : ℝ :=
  B k * (Real.exp ((p : ℝ) * L k) * (p : ℝ) *
    (min (L k) (ω k R) + L k / ((R : ℝ) + 1)))

/-- A summable majorant for all cutoffs gives summability at every cutoff
and a vanishing total commutator cost as the cutoff tends to infinity. -/
theorem bandCost_summable_tendsto_zero (N : ℕ → ℕ) (B L : ℕ → ℝ)
    (ω : ℕ → ℕ → ℝ) (p : ℕ) (hB : ∀ k, 0 ≤ B k) (hL : ∀ k, 0 ≤ L k)
    (hω : ∀ k R, 0 ≤ ω k R) (hωlim : ∀ k, Tendsto (ω k) atTop (𝓝 0))
    (hmajor : Summable fun k => (N k : ℝ) *
      (B k * (Real.exp ((p : ℝ) * L k) * (p : ℝ) * L k))) :
    (∀ R, Summable fun k => (N k : ℝ) * bandCost B L ω p R k) ∧
      Tendsto (fun R => ∑' k, (N k : ℝ) * bandCost B L ω p R k) atTop (𝓝 0) := by
  let cost (R k : ℕ) := (N k : ℝ) * bandCost B L ω p R k
  let major (k : ℕ) := (N k : ℝ) * (B k * (Real.exp ((p : ℝ) * L k) * (p : ℝ) * L k))
  have hnonneg (R k : ℕ) : 0 ≤ cost R k := by
    dsimp [cost, bandCost]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB k)
      (mul_nonneg (by positivity) (add_nonneg (le_min (hL k) (hω k R))
        (div_nonneg (hL k) (by positivity)))))
  have hle (R k : ℕ) : cost R k ≤ 2 * major k := by
    have hdenom : (1 : ℝ) ≤ (R : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg R)
    have hsum : min (L k) (ω k R) + L k / ((R : ℝ) + 1) ≤ L k + L k :=
      add_le_add (min_le_left _ _) (div_le_self (hL k) hdenom)
    calc
      cost R k ≤ (N k : ℝ) * (B k * (Real.exp ((p : ℝ) * L k) * (p : ℝ) *
          (L k + L k))) := by
        unfold cost bandCost
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (hB k)
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * major k := by dsimp [major]; ring
  have hs : Summable (fun k => 2 * major k) := hmajor.mul_left 2
  refine ⟨fun R => hs.of_nonneg_of_le (hnonneg R) (hle R), ?_⟩
  have hlim (k : ℕ) : Tendsto (fun R => cost R k) atTop (𝓝 0) := by
    have hmin : Tendsto (fun R => min (L k) (ω k R)) atTop (𝓝 0) := by
      simpa only [min_eq_right (hL k)] using
        (tendsto_const_nhds (x := L k)).min (hωlim k)
    have hdiv : Tendsto (fun R : ℕ => L k / ((R : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        (tendsto_const_nhds (x := L k)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hadd : Tendsto (fun R => min (L k) (ω k R) + L k / ((R : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hmin.add hdiv
    simpa only [cost, bandCost, mul_assoc, mul_zero] using
      (tendsto_const_nhds (x := (N k : ℝ) * B k * (Real.exp ((p : ℝ) * L k) * (p : ℝ)))).mul
        hadd
  have hbound : ∀ᶠ R in atTop, ∀ k, ‖cost R k‖ ≤ 2 * major k :=
    Eventually.of_forall fun R k => by rw [Real.norm_of_nonneg (hnonneg R k)]; exact hle R k
  have htotal := tendsto_tsum_of_dominated_convergence (f := cost) (g := fun _ => 0)
    hs hlim hbound
  simpa only [cost, tsum_zero] using htotal

/-- The polynomial and geometric band envelope absorbs the square-root exponential factor
at each fixed power `p`. -/
theorem bandMajorant_summable (f p : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun k : ℕ => (((4 * k + 1) ^ f : ℕ) : ℝ) *
      (((2 : ℝ)⁻¹) ^ (k + 4) *
        (Real.exp ((p : ℝ) * (C * Real.sqrt (k : ℝ))) * (p : ℝ) *
          (C * Real.sqrt (k : ℝ)))) := by
  let r := Real.log 2 / 2
  let a := (p : ℝ) * C
  have hr : 0 < r := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hexp (k : ℕ) : Real.exp (a * Real.sqrt (k : ℝ)) ≤
      Real.exp (a ^ 2 / (4 * r)) * Real.exp (r * (k : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_monotone
    have hsquare : 0 ≤ (a - 2 * r * Real.sqrt (k : ℝ)) ^ 2 := sq_nonneg _
    have hsqrt : r ^ 2 * Real.sqrt (k : ℝ) ^ 2 = r ^ 2 * (k : ℝ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg k)]
    have h : a * Real.sqrt (k : ℝ) - r * (k : ℝ) ≤ a ^ 2 / (4 * r) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * r)).2
      nlinarith only [hsquare, hsqrt]
    linarith only [h]
  have hgeom (k : ℕ) : ((2 : ℝ)⁻¹) ^ (k + 4) * Real.exp (r * (k : ℝ)) =
      ((2 : ℝ)⁻¹) ^ 4 * Real.exp (-r * (k : ℝ)) := by
    have hbase : ((2 : ℝ)⁻¹) = Real.exp (-(2 * r)) := by
      rw [Real.exp_neg, show 2 * r = Real.log 2 by dsimp [r]; ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hpow : ((2 : ℝ)⁻¹) ^ k = Real.exp ((k : ℝ) * (-(2 * r))) := by
      rw [hbase, Real.exp_nat_mul]
    calc
      _ = ((2 : ℝ)⁻¹) ^ 4 * (Real.exp ((k : ℝ) * (-(2 * r))) *
          Real.exp (r * (k : ℝ))) := by rw [pow_add, hpow]; ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring
  let constant := (5 : ℝ) ^ f * ((2 : ℝ)⁻¹) ^ 4 * Real.exp (a ^ 2 / (4 * r)) * a
  apply ((Real.summable_pow_mul_exp_neg_nat_mul (f + 1) hr).mul_left constant).of_nonneg_of_le
  · intro k
    positivity
  · intro k
    by_cases hk : k = 0
    · simp [hk]
    have hkone : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    have hpoly : (4 * (k : ℝ) + 1) ^ f ≤ (5 * (k : ℝ)) ^ f := by
      gcongr
      linarith only [hkone]
    have hsqrtle : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr hkone) (Nat.cast_nonneg (α := ℝ) k)]
    push_cast
    change (4 * (k : ℝ) + 1) ^ f *
      (((2 : ℝ)⁻¹) ^ (k + 4) *
        (Real.exp ((p : ℝ) * (C * Real.sqrt (k : ℝ))) * (p : ℝ) *
          (C * Real.sqrt (k : ℝ)))) ≤ _
    calc
      _ = (4 * (k : ℝ) + 1) ^ f * (((2 : ℝ)⁻¹) ^ (k + 4) *
          (Real.exp (a * Real.sqrt (k : ℝ)) * a * Real.sqrt (k : ℝ))) := by
        dsimp [a]
        rw [mul_assoc (p : ℝ) C]
        ring
      _ ≤ (5 * (k : ℝ)) ^ f * (((2 : ℝ)⁻¹) ^ (k + 4) *
          ((Real.exp (a ^ 2 / (4 * r)) * Real.exp (r * (k : ℝ))) * a *
            (k : ℝ))) := by
        apply mul_le_mul hpoly _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (hexp k) ha) hsqrtle
          (Real.sqrt_nonneg _) (by positivity)
      _ = constant * ((k : ℝ) ^ (f + 1) * Real.exp (-r * (k : ℝ))) := by
        have hfactor := hgeom k
        rw [mul_pow, pow_succ]
        dsimp [constant]
        calc
          _ = (5 : ℝ) ^ f * Real.exp (a ^ 2 / (4 * r)) * a * ((k : ℝ) ^ f * k) *
              (((2 : ℝ)⁻¹) ^ (k + 4) * Real.exp (r * (k : ℝ))) := by ring
          _ = _ := by rw [hfactor]; ring

end QG.Spectral
