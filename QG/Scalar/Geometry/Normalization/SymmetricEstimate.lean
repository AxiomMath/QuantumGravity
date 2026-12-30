import QG.Scalar.Geometry.Normalization.Vacuum

/-! Transfer a symmetric linearization estimate on X₂ to the unweighted
amplitude norm. Iteration uses only amplitudes in X₂. No weak extension
of the operator, nor comparison in the opposite direction, is required. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical.BH.RegularFlow

private theorem ratio_le_of_log_convex (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hs : ∀ n, a (n + 1) ^ 2 ≤ a (n + 2) * a n)
    {C K : ℝ} (hC : 0 ≤ C) (hb : ∀ n, a n ≤ C ^ n * K) :
    a 1 ≤ C * a 0 := by
  by_contra! h
  have h1 := (mul_nonneg hC (ha 0)).trans_lt h
  have h0 : 0 < a 0 := by
    by_contra! hle
    have he := (ha 0).antisymm hle
    have hh : a 1 ^ 2 ≤ a 2 * a 0 := hs 0
    rw [← he, mul_zero] at hh
    exact (pow_pos h1 2).not_ge hh
  obtain ⟨t, ht, hta⟩ := exists_between ((lt_div_iff₀ h0).mpr h)
  have ht0 := hC.trans_lt ht
  have hg (n : ℕ) : t * a n < a (n + 1) := by
    induction n with
    | zero => exact (lt_div_iff₀ h0).mp hta
    | succ n ih =>
      have hp := (mul_nonneg ht0.le (ha n)).trans_lt ih
      apply lt_of_mul_lt_mul_right _ (ha n)
      calc
        t * a (n + 1) * a n = t * a n * a (n + 1) := by ring
        _ < a (n + 1) ^ 2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right ih hp
        _ ≤ _ := hs n
  have hl (n : ℕ) : t ^ n * a 0 ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih ht0.le).trans (hg n).le
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hC ht0.le)
    ((div_lt_one ht0).mpr ht)).mul_const K
  rw [zero_mul] at hlim
  apply h0.not_ge
  refine ge_of_tendsto hlim (.of_forall fun n => ?_)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht0 n), mul_comm (a 0)]
  exact (hl n).trans (hb n)

/-- Symmetry for the physical real pairing transfers a strong operator
bound to L² with the same constant. In particular this applies to the
difference of the reduced Hessian from its vacuum value. -/
theorem symmetric_X2_bound (T : Amp → Amp) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ v, X 2 v → X 2 (T v) ∧ ‖coordinates 2 (T v)‖ ≤ C * ‖coordinates 2 v‖)
    (hs : ∀ v w, X 2 v → X 2 w → (pairAmp (T v) w).re = (pairAmp (T w) v).re)
    (v : Amp) (hv : X 2 v) : normAmp (T v) ≤ C * normAmp v := by
  let u (n : ℕ) := T^[n] v
  have step (n : ℕ) : u (n + 1) = T (u n) := Function.iterate_succ_apply' T n v
  have hx (n : ℕ) : X 2 (u n) := by
    induction n with
    | zero => exact hv
    | succ n ih => rw [step]; exact (hb _ ih).1
  have hw (n : ℕ) : Amplitude (u n) ∧ normAmp (u n) ≤ xNorm 2 (u n) := by
    have h := lower_X (n := 0) (by decide) (hx n)
    have hz : xWeight 0 (u n) = u n := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, xNorm, hz] using h
  have hg (n : ℕ) : ‖coordinates 2 (u n)‖ ≤ C ^ n * ‖coordinates 2 v‖ := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [step, pow_succ', mul_assoc]
      exact (hb _ (hx n)).2.trans (mul_le_mul_of_nonneg_left ih hC)
  let K := Real.sqrt (Fintype.card Component) * ‖coordinates 2 v‖
  apply ratio_le_of_log_convex (fun n => normAmp (u n)) (fun _ => Real.sqrt_nonneg _) _ hC (K := K)
  · intro n
    refine (hw n).2.trans ((xNorm_le_coordinates (hx n)).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hg n) (Real.sqrt_nonneg _)).trans_eq (mul_left_comm _ _ _)
  · intro n
    have he := hs (u n) (u (n+1)) (hx n) (hx (n+1))
    rw [← step, ← step (n+1), pair_norm_sq (hw (n+1)).1, ← Complex.ofReal_pow,
      Complex.ofReal_re] at he
    exact he.le.trans ((Complex.re_le_norm _).trans (pair_bound (hw (n+2)).1 (hw n).1))

end QG.Scalar.Geometry
