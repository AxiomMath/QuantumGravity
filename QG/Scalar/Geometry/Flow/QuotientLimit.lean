import QG.Scalar.Geometry.Flow.ScaleInterpolation
import QG.Scalar.Geometry.Flow.DyadicLimit
import QG.Scalar.Geometry.Flow.CutCompact

/-! A strong quotient limit from a weak convergence rate and growing high norms. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2800000

/-- A physical square-root Cauchy rate and inverse-step growth in each
higher norm yield convergence uniformly in every weighted phase coordinate. -/
theorem strong_quotient_limit {ι : Type*} {S : Set ι} {q : ℝ → ι → Amp} {r C : ℝ}
    (hr : 0 < r) (hc : 0 < C)
    (hs : ∀ h, 0 < |h| → |h| ≤ r → ∀ i ∈ S, SmoothEnergy (q h i))
    (hw : ∀ h k, 0 < |h| → |h| ≤ r → 0 < |k| → |k| ≤ r → ∀ i ∈ S,
      normAmp (q h i - q k i) ≤ C * (Real.sqrt |h| + Real.sqrt |k|))
    (hh : ∀ m, ∃ D > 0, ∀ h, 0 < |h| → |h| ≤ r → ∀ i ∈ S, xNorm m (q h i) ≤ D / |h|) :
    ∃ v : ι → Amp, (∀ i ∈ S, SmoothEnergy (v i)) ∧
      ∀ m, TendstoUniformlyOn (fun h i => coordinates m (q h i)) (coordinates m ∘ v) (𝓝[≠] 0) S := by
  let d (n : ℕ) := r * ((1 / 2 : ℝ) ^ n) ^ 8
  have hdpos (n : ℕ) : 0 < d n := by dsimp only [d]; positivity
  have hdmono : Antitone d := by
    intro n j hnj
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnj) _)
      hr.le
  have hdle (n : ℕ) : d n ≤ r := by simpa [d] using hdmono (Nat.zero_le n)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, zero_pow (by decide : 8 ≠ 0), mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow 8).const_mul r
  have hdyadic (n : ℕ) : 0 < |d n| ∧ |d n| ≤ r := by
    rw [abs_of_pos (hdpos n)]
    exact ⟨hdpos n, hdle n⟩
  refine smooth_limit_of_dyadic_control (S := S) (q := q) hdpos hdmono hd
    (fun n => hs (d n) (hdyadic n).1 (hdyadic n).2) ?_
  intro m
  obtain ⟨D, hD, hhigh⟩ := hh (4 * m)
  let L := 2 * C * Real.sqrt r
  let H := 512 * D / r
  let B := L ^ 3 * H
  have hB : 0 ≤ B := by dsimp only [B, L, H]; positivity
  let K := Real.sqrt (Real.sqrt B)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK₄ : K ^ 4 = B := by
    rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, show K ^ 2 = Real.sqrt B from
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hB]
  refine ⟨K, ?_⟩
  intro n h hl hu i hi
  let p : ℝ := (1 / 2 : ℝ) ^ n
  have hp : 0 < p := by dsimp only [p]; positivity
  have hhpos : 0 < |h| := (hdpos (n + 1)).trans_le hl
  have hhle : |h| ≤ r := hu.trans (hdle n)
  have hxs := hs h hhpos hhle i hi
  have hds := hs (d n) (hdyadic n).1 (hdyadic n).2 i hi
  let w := q h i - q (d n) i
  have hws : SmoothEnergy w := fun j => x_sub (hxs j) (hds j)
  have hdsqrt : Real.sqrt (d n) = Real.sqrt r * p ^ 4 := by
    change Real.sqrt (r * p ^ 8) = _
    rw [Real.sqrt_mul hr.le, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hp.le _)]
  have hW : normAmp w ≤ L * p ^ 4 := by
    refine (hw h (d n) hhpos hhle (hdyadic n).1 (hdyadic n).2 i hi).trans ?_
    rw [abs_of_pos (hdpos n)]
    have hcmp := Real.sqrt_le_sqrt hu
    calc
      _ ≤ C * (Real.sqrt (d n) + Real.sqrt (d n)) :=
        mul_le_mul_of_nonneg_left (add_le_add hcmp le_rfl) hc.le
      _ = _ := by rw [hdsqrt]; dsimp only [L]; ring
  have hdnext : d (n + 1) = r * (p / 2) ^ 8 := by
    simp only [d, p, pow_succ, div_eq_mul_inv, one_mul]
  have hH : xNorm (4 * m) w * p ^ 8 ≤ H := by
    have h₁ := (hhigh h hhpos hhle i hi).trans
      (div_le_div_of_nonneg_left hD.le (hdpos (n + 1)) hl)
    have h₂ : xNorm (4 * m) (q (d n) i) ≤ D / d (n + 1) := by
      refine (hhigh (d n) (hdyadic n).1 (hdyadic n).2 i hi).trans ?_
      rw [abs_of_pos (hdpos n)]
      exact div_le_div_of_nonneg_left hD.le (hdpos (n + 1)) (hdmono (Nat.le_succ n))
    calc
      _ ≤ (D / d (n + 1) + D / d (n + 1)) * p ^ 8 :=
        mul_le_mul_of_nonneg_right ((xNorm_sub_le_add (hxs (4 * m)) (hds (4 * m))).trans
          (add_le_add h₁ h₂)) (pow_nonneg hp.le _)
      _ = H := by
        rw [hdnext]
        dsimp only [H]
        field_simp [hr.ne', hp.ne']
        ring
  have hmul : xNorm m w ^ 4 * p ^ 8 ≤ (K * p) ^ 4 * p ^ 8 := by
    calc
      _ ≤ (normAmp w ^ 3 * xNorm (4 * m) w) * p ^ 8 :=
        mul_le_mul_of_nonneg_right (xNorm_interp_four hws) (pow_nonneg hp.le _)
      _ = normAmp w ^ 3 * (xNorm (4 * m) w * p ^ 8) := mul_assoc _ _ _
      _ ≤ (L * p ^ 4) ^ 3 * H := mul_le_mul
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hW _) hH
        (mul_nonneg (xNorm_nonneg _ _) (pow_nonneg hp.le _)) (by dsimp only [L]; positivity)
      _ = _ := by simp only [mul_pow, hK₄, B]; ring
  have hstrong : xNorm m w ≤ K * p :=
    le_of_pow_le_pow_left₀ (n := 4) (by decide) (mul_nonneg hK hp.le)
      (le_of_mul_le_mul_right hmul (pow_pos hp _))
  rw [dist_eq_norm, ← coordinates_sub (hxs m) (hds m)]
  exact (coordinates_norm_le_xNorm (hws m)).trans hstrong

end QG.Scalar.Geometry.Dirichlet
