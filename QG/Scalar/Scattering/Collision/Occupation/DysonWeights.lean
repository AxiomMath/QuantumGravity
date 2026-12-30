import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The scalar majorant for the number-weighted ordered Dyson series. -/

noncomputable section

namespace QG.Scalar.Scattering

/-- In at most `k` nearest-neighbor steps the count can increase by at most `k`. -/
theorem dyson_path_count_le (count : ℕ → ℕ) (n j : ℕ)
    (hstart : count 0 = n) (hjump : ∀ k < j, count (k + 1) ≤ count k + 1) :
    ∀ k ≤ j, count k ≤ n + k := by
  intro k
  induction k with
  | zero => simp [hstart]
  | succ k ih =>
    intro hk
    exact (hjump k (by omega)).trans (Nat.add_le_add_right (ih (by omega)) 1)

private theorem dyson_rising_prod (n j : ℕ) :
    (∏ k ∈ Finset.range j, (1 + (n : ℝ) + (k : ℝ))) = ((n + j).factorial : ℝ) / n.factorial := by
  induction j with
  | zero => simp [Nat.factorial_ne_zero]
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, Nat.add_succ, Nat.factorial_succ]
    push_cast
    ring

/-- The product of the per-step bounds gives exactly the square-root
factorial ratio for one path. The step cost is evaluated at the starting count
of that step. -/
theorem dyson_path_product_le (count : ℕ → ℕ) (cost : ℕ → ℝ) (C : ℝ)
    (n j : ℕ) (hC : 0 ≤ C) (hstart : count 0 = n)
    (hjump : ∀ k < j, count (k + 1) ≤ count k + 1)
    (hcost : ∀ k < j, 0 ≤ cost k ∧ cost k ≤ C * Real.sqrt (1 + (count k : ℝ))) :
    (∏ k ∈ Finset.range j, cost k) ≤ C ^ j * Real.sqrt (((n + j).factorial : ℝ) / n.factorial) := by
  calc
    _ ≤ ∏ k ∈ Finset.range j, C * Real.sqrt (1 + (n : ℝ) + (k : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun k hk => (hcost k (Finset.mem_range.mp hk)).1) ?_
      intro k hk
      have hk' := Finset.mem_range.mp hk
      apply (hcost k hk').2.trans
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC
      have hc : (count k : ℝ) ≤ (n : ℝ) + (k : ℝ) := by
        exact_mod_cast dyson_path_count_le count n j hstart hjump k hk'.le
      linarith only [hc]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Real.sqrt_prod _ (fun _ _ => by positivity), dyson_rising_prod]

/-- The bound for the sum of both jump orientations per step, after the
ordered time-simplex factor. -/
def dysonCountMajorant (C t : ℝ) (n j : ℕ) : ℝ :=
  (2 * C * |t|) ^ j / j.factorial * Real.sqrt (((n + j).factorial : ℝ) / n.factorial)

/-- Uniform bound for the sum over the elementary up/down sign words.
Forbidden words may have zero step costs. -/
theorem dyson_signed_path_sum_le (C t : ℝ) (n j : ℕ) (hC : 0 ≤ C)
    (count : (Fin j → Bool) → ℕ → ℕ) (cost : (Fin j → Bool) → ℕ → ℝ)
    (hstart : ∀ w, count w 0 = n) (hjump : ∀ w k, k < j → count w (k + 1) ≤ count w k + 1)
    (hcost : ∀ w k, k < j → 0 ≤ cost w k ∧ cost w k ≤ C * Real.sqrt (1 + (count w k : ℝ))) :
    (∑ w : Fin j → Bool, (|t| ^ j / j.factorial) * ∏ k ∈ Finset.range j, cost w k) ≤
      dysonCountMajorant C t n j := by
  calc
    _ ≤ ∑ _w : Fin j → Bool, (|t| ^ j / j.factorial) *
        (C ^ j * Real.sqrt (((n + j).factorial : ℝ) / n.factorial)) := by
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact dyson_path_product_le (count w) (cost w) C n j hC (hstart w) (hjump w) (hcost w)
    _ = _ := by
      simp only [dysonCountMajorant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_pi_const, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

/-- Starting at count `n`, a length-`j` path carries at most the output
weight at count `n+j`. -/
def dysonWeightedMajorant (C t θ' θ : ℝ) (n j : ℕ) : ℝ :=
  Real.exp (θ' * ((n : ℝ) + j) - θ * n) * dysonCountMajorant C t n j

theorem dysonWeightedMajorant_nonneg {C t θ' θ : ℝ} (hC : 0 ≤ C) (n j : ℕ) :
    0 ≤ dysonWeightedMajorant C t θ' θ n j := by
  unfold dysonWeightedMajorant dysonCountMajorant
  positivity

/-- With nonnegative output exponent the same majorant controls the actual
terminal count on every sign word. -/
theorem dyson_weighted_signed_path_sum_le (C t θ' θ : ℝ) (n j : ℕ)
    (hC : 0 ≤ C) (hθ' : 0 ≤ θ')
    (count : (Fin j → Bool) → ℕ → ℕ) (cost : (Fin j → Bool) → ℕ → ℝ)
    (hstart : ∀ w, count w 0 = n) (hjump : ∀ w k, k < j → count w (k + 1) ≤ count w k + 1)
    (hcost : ∀ w k, k < j → 0 ≤ cost w k ∧ cost w k ≤ C * Real.sqrt (1 + (count w k : ℝ))) :
    (∑ w : Fin j → Bool, Real.exp (θ' * (count w j : ℝ) - θ * n) *
      ((|t| ^ j / j.factorial) * ∏ k ∈ Finset.range j, cost w k)) ≤
      dysonWeightedMajorant C t θ' θ n j := by
  unfold dysonWeightedMajorant
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (dyson_signed_path_sum_le C t n j hC count cost hstart hjump hcost) (Real.exp_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (by
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun k hk => (hcost w k (Finset.mem_range.mp hk)).1))
  apply Real.exp_le_exp.mpr
  have h : (count w j : ℝ) ≤ (n : ℝ) + (j : ℝ) := by
    exact_mod_cast dyson_path_count_le (count w) n j (hstart w) (hjump w) j le_rfl
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left h hθ') _

/-- The binomial coefficient costs an arbitrarily small exponential per
starting particle, at an explicit exponential price per step. -/
theorem dyson_binomial_le (n j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ((n + j).choose j : ℝ) ≤ (1 + ε) ^ n * (1 + ε⁻¹) ^ j := by
  have h : ε ^ j * ((n + j).choose j : ℝ) ≤ (ε + 1) ^ (n + j) := by
    rw [add_pow]
    have hj : j ∈ Finset.range (n + j + 1) := Finset.mem_range.mpr (by omega)
    simpa only [one_pow, mul_one] using
      Finset.single_le_sum (f := fun k => ε ^ k * (1 : ℝ) ^ (n + j - k) * ((n + j).choose k : ℝ))
        (fun _ _ => by positivity) hj
  have hεj := pow_pos hε j
  have hd : ((n + j).choose j : ℝ) ≤ (ε + 1) ^ (n + j) / ε ^ j :=
    (le_div_iff₀ hεj).mpr (by simpa only [mul_comm] using h)
  have he : (1 + ε⁻¹) * ε = 1 + ε := by
    rw [add_mul, inv_mul_cancel₀ hε.ne', one_mul, add_comm]
  calc
    _ ≤ (ε + 1) ^ (n + j) / ε ^ j := hd
    _ = _ := by
      apply (div_eq_iff hεj.ne').mpr
      rw [mul_assoc, ← mul_pow, he, add_comm ε 1, pow_add]

private theorem sqrt_pow_nn {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    Real.sqrt (x ^ j) = Real.sqrt x ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx j), ih, pow_succ]

private theorem dysonCountMajorant_choose (C t : ℝ) (n j : ℕ) :
    dysonCountMajorant C t n j =
      Real.sqrt ((n + j).choose j : ℝ) * ((2 * C * |t|) ^ j / Real.sqrt j.factorial) := by
  have hchoose : (((n + j).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * n.factorial =
      ((n + j).factorial : ℝ) := by
    exact_mod_cast (show (n + j).choose j * j.factorial * n.factorial = (n + j).factorial by
      rw [Nat.mul_right_comm, Nat.add_choose_mul_factorial_mul_factorial])
  rw [dysonCountMajorant, (div_eq_iff (by positivity : (n.factorial : ℝ) ≠ 0)).mpr hchoose.symm,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  have hj : 0 < Real.sqrt (j.factorial : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ (j.factorial : ℝ) by positivity)
  nth_rw 1 [← hsq]
  rw [pow_two]
  field_simp [hj.ne']

/-- Pointwise product majorant, with the starting-count and path-length
factors kept separate. -/
theorem dysonWeightedMajorant_le_product (C t θ' θ : ℝ) (n j : ℕ) {ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) :
    dysonWeightedMajorant C t θ' θ n j ≤
      (Real.exp (θ' - θ) * Real.sqrt (1 + ε)) ^ n *
      ((2 * C * |t| * Real.exp θ' * Real.sqrt (1 + ε⁻¹)) ^ j / Real.sqrt j.factorial) := by
  have hchoose := Real.sqrt_le_sqrt (dyson_binomial_le n j hε)
  rw [Real.sqrt_mul (by positivity), sqrt_pow_nn (by positivity), sqrt_pow_nn (by positivity)] at hchoose
  have hexp : Real.exp (θ' * ((n : ℝ) + j) - θ * n) =
      (Real.exp (θ' - θ)) ^ n * (Real.exp θ') ^ j := by
    rw [show θ' * ((n : ℝ) + j) - θ * n = n * (θ' - θ) + j * θ' by ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [dysonWeightedMajorant, hexp, dysonCountMajorant_choose]
  calc
    _ ≤ Real.exp (θ' - θ) ^ n * Real.exp θ' ^ j *
      ((Real.sqrt (1 + ε) ^ n * Real.sqrt (1 + ε⁻¹) ^ j) *
        ((2 * C * |t|) ^ j / Real.sqrt j.factorial)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by positivity)
    _ = _ := by simp only [mul_pow]; ring

/-- The square-root factorial denominator dominates every exponential. -/
theorem summable_pow_div_sqrt_factorial (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun j : ℕ => x ^ j / Real.sqrt j.factorial) := by
  let A := Real.sqrt (Real.exp ((2 * x) ^ 2))
  have hbound (j : ℕ) : (2 * x) ^ j / Real.sqrt j.factorial ≤ A := by
    change _ ≤ Real.sqrt (Real.exp ((2 * x)^2))
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Real.exp_nonneg _), div_pow,
      Real.sq_sqrt (show 0 ≤ (j.factorial : ℝ) by positivity), ← pow_mul, mul_comm j 2, pow_mul]
    exact Real.pow_div_factorial_le_exp ((2 * x) ^ 2) (sq_nonneg (2 * x)) j
  have hcomp (j : ℕ) : x ^ j / Real.sqrt j.factorial ≤ A * (1 / 2) ^ j := by
    calc
      _ = ((2 * x) ^ j / Real.sqrt j.factorial) * (1 / 2) ^ j := by
        rw [div_mul_eq_mul_div, ← mul_pow, show 2 * x * (1 / 2) = x by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound j) (by positivity)
  exact Summable.of_nonneg_of_le (fun _ => by positivity) hcomp (summable_geometric_two.mul_left A)

/-- The genuine double series over starting count and Dyson order is summable
for every finite time and every strictly smaller output exponent. -/
theorem dysonWeightedMajorant_summable (C t θ' θ : ℝ) (hC : 0 ≤ C) (hθ : θ' < θ) :
    Summable (fun p : ℕ × ℕ => dysonWeightedMajorant C t θ' θ p.1 p.2) := by
  let ε := Real.exp (θ - θ') - 1
  have hε : 0 < ε := by
    dsimp [ε]
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (sub_pos.mpr hθ)
  let r := Real.exp (θ' - θ) * Real.sqrt (1 + ε)
  let s := 2 * C * |t| * Real.exp θ' * Real.sqrt (1 + ε⁻¹)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hr : r < 1 := by
    dsimp [r]
    rw [show 1 + ε = Real.exp (θ - θ') by dsimp [ε]; ring, ← Real.exp_half, ← Real.exp_add,
      ← Real.exp_zero, Real.exp_lt_exp]
    linarith
  have hgeom := summable_geometric_of_lt_one hr₀ hr
  have hfac := summable_pow_div_sqrt_factorial s hs₀
  have hprod : Summable (fun p : ℕ × ℕ => r ^ p.1 * (s ^ p.2 / Real.sqrt p.2.factorial)) := by
    apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
    refine ⟨fun n => hfac.mul_left (r ^ n), ?_⟩
    simp_rw [tsum_mul_left]
    exact hgeom.mul_right _
  exact Summable.of_nonneg_of_le (fun p => dysonWeightedMajorant_nonneg hC p.1 p.2)
    (fun p => dysonWeightedMajorant_le_product C t θ' θ p.1 p.2 hC hε) hprod

/-- One summable series dominates all the ordered terms at times `|t| ≤ T`. -/
theorem dysonWeightedMajorant_time_le (C t T θ' θ : ℝ) (n j : ℕ) (hC : 0 ≤ C)
    (ht : |t| ≤ T) :
    dysonWeightedMajorant C t θ' θ n j ≤ dysonWeightedMajorant C T θ' θ n j := by
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  unfold dysonWeightedMajorant dysonCountMajorant
  rw [abs_of_nonneg hT]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)) j


/-- Every finite truncation is controlled by one finite constant on a bounded
time interval. This estimate assumes only the scalar Dyson majorant. -/
theorem dysonWeightedMajorant_uniform_finite_sum (C T θ' θ : ℝ)
    (hC : 0 ≤ C) (hθ : θ' < θ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |t| ≤ T → ∀ S : Finset (ℕ × ℕ),
      (∑ p ∈ S, dysonWeightedMajorant C t θ' θ p.1 p.2) ≤ B := by
  let f (p : ℕ × ℕ) := dysonWeightedMajorant C T θ' θ p.1 p.2
  have hf : Summable f := dysonWeightedMajorant_summable C T θ' θ hC hθ
  have hf₀ (p : ℕ × ℕ) : 0 ≤ f p := dysonWeightedMajorant_nonneg hC p.1 p.2
  refine ⟨∑' p, f p, tsum_nonneg hf₀, fun t ht S => ?_⟩
  calc
    _ ≤ ∑ p ∈ S, f p :=
      Finset.sum_le_sum fun p _ => dysonWeightedMajorant_time_le C t T θ' θ p.1 p.2 hC ht
    _ ≤ _ := hf.sum_le_tsum S (fun p _ => hf₀ p)

end QG.Scalar.Scattering
