import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePriceProfile
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The one-date flag weights in Volume V, at the literal dyad scales.
The label `(good, 0)` in each list is the aggregated initial interval. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Laboratory

private def logDistance (a : ℝ) (n : ℕ) : ℝ :=
  (Real.log 2) ^ 2 + (Real.log ((2 : ℝ) ^ n / a)) ^ 2

private theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem logTwo_sq_le_one : (Real.log 2) ^ 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  simpa only [one_pow] using pow_le_pow_left₀ logTwo_pos.le (show Real.log 2 ≤ 1 by linarith) 2

private theorem logDistance_pos (a : ℝ) (n : ℕ) : 0 < logDistance a n := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos logTwo_pos) (sq_nonneg _)

/-- The book's one plus the squared base-two log-distance to the nearest
of the three centers, multiplied by `(log 2)²` to fit the finite
information envelope. Both dyad lists use the same distance. -/
def oneDateDyadFlagWeight (B μ : ℝ) (j : Bool × ℕ) : ℝ :=
  min (logDistance 1 j.2) (min (logDistance μ j.2) (logDistance (oneDateCrossover B) j.2))

theorem oneDateDyadFlagWeight_pos (B μ : ℝ) (j : Bool × ℕ) :
    0 < oneDateDyadFlagWeight B μ j :=
  lt_min (logDistance_pos ..) (lt_min (logDistance_pos ..) (logDistance_pos ..))

theorem oneDateDyadFlagWeight_le_scale (B μ : ℝ) (j : Bool × ℕ) :
    oneDateDyadFlagWeight B μ j ≤ 1 + (Real.log ((2 : ℝ) ^ j.2)) ^ 2 := by
  unfold oneDateDyadFlagWeight
  refine (min_le_left _ _).trans ?_
  rw [logDistance, div_one]
  exact add_le_add_left logTwo_sq_le_one _

theorem oneDateDyadFlagWeight_le_crossover (B μ : ℝ) (j : Bool × ℕ) :
    oneDateDyadFlagWeight B μ j ≤ 1 + (Real.log ((2 : ℝ) ^ j.2 / oneDateCrossover B)) ^ 2 := by
  unfold oneDateDyadFlagWeight
  exact ((min_le_right _ _).trans (min_le_right _ _)).trans
    (add_le_add_left logTwo_sq_le_one _)

/-- Each aggregated initial interval keeps the positive weight of the
central bin, regardless of the two moving centers. -/
theorem oneDateDyadFlagWeight_initial (B μ : ℝ) (good : Bool) :
    oneDateDyadFlagWeight B μ (good, 0) = (Real.log 2) ^ 2 := by
  have h (a : ℝ) : (Real.log 2) ^ 2 ≤ logDistance a 0 :=
    le_add_of_nonneg_right (sq_nonneg _)
  unfold oneDateDyadFlagWeight
  change min (logDistance 1 0) _ = _
  rw [show logDistance 1 0 = (Real.log 2) ^ 2 by simp [logDistance]]
  exact min_eq_left (le_min (h _) (h _))

private def latticeKernel (j : Bool × ℤ) : ℝ := (1 + (j.2 : ℝ) ^ 2)⁻¹

private theorem latticeKernel_nonneg (j : Bool × ℤ) : 0 ≤ latticeKernel j := by
  unfold latticeKernel
  positivity

private theorem latticeKernel_summable : Summable latticeKernel := by
  classical
  apply (summable_prod_of_nonneg latticeKernel_nonneg).mpr
  refine ⟨fun b => ?_, Summable.of_finite⟩
  have h : Summable (fun n : ℤ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have hu := h.update (0 : ℤ) 1
  apply Summable.of_nonneg_of_le (fun n => latticeKernel_nonneg (b, n)) _ hu
  intro n
  by_cases hn : n = 0
  · subst n
    norm_num [Function.update, latticeKernel]
  · rw [Function.update_of_ne hn]
    have hpos : 0 < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
    change (1 + (n : ℝ) ^ 2)⁻¹ ≤ 1 / (n : ℝ) ^ 2
    rw [← one_div]
    exact one_div_le_one_div_of_le hpos (by linarith)

private def shiftFactor : ℝ := 3 / (Real.log 2) ^ 2

private theorem shiftFactor_pos : 0 < shiftFactor := by
  exact div_pos (by norm_num) (sq_pos_of_pos logTwo_pos)

private def shiftDyad (a : ℝ) : (Bool × ℕ) ↪ (Bool × ℤ) where
  toFun j := (j.1, (j.2 : ℤ) - ⌊Real.log a / Real.log 2⌋)
  inj' := by
    intro i j hij
    refine Prod.ext ?_ ?_
    · exact congrArg (fun x : Bool × ℤ => x.1) hij
    · have h := congrArg (fun x : Bool × ℤ => x.2) hij
      dsimp at h
      omega

private theorem inv_logDistance_le {a : ℝ} (ha : 0 < a) (j : Bool × ℕ) :
    (logDistance a j.2)⁻¹ ≤ shiftFactor * latticeKernel (shiftDyad a j) := by
  let c := Real.log 2
  let t := Real.log a / c
  let k := ⌊t⌋
  let d := Real.log ((2 : ℝ) ^ j.2 / a)
  have hc : 0 < c := logTwo_pos
  have hlow : 0 ≤ t - (k : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hhigh : t - (k : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one t]
  have herr := pow_le_pow_left₀ hlow hhigh 2
  have hlog : d = c * ((j.2 : ℝ) - t) := by
    dsimp [t, d, c]
    rw [Real.log_div (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) ha.ne', Real.log_pow]
    field_simp [show Real.log 2 ≠ 0 from hc.ne']
  have hshift : 1 + ((j.2 : ℝ) - (k : ℝ)) ^ 2 ≤ 3 * (1 + ((j.2 : ℝ) - t) ^ 2) := by
    nlinarith only [herr, sq_nonneg (((j.2 : ℝ) - t) - (t - (k : ℝ))),
      sq_nonneg ((j.2 : ℝ) - t)]
  have hbound : 1 + ((j.2 : ℝ) - (k : ℝ)) ^ 2 ≤ shiftFactor * (c ^ 2 + d ^ 2) := by
    convert hshift using 1
    change 3 / c ^ 2 * (c ^ 2 + d ^ 2) = _
    rw [hlog]
    field_simp [hc.ne']
  change (c ^ 2 + d ^ 2)⁻¹ ≤ shiftFactor * (1 + ((↑((j.2 : ℤ) - k) : ℝ)) ^ 2)⁻¹
  rw [Int.cast_sub, Int.cast_natCast, ← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using hbound

private theorem sum_inv_logDistance_le {a : ℝ} (ha : 0 < a) (J : Finset (Bool × ℕ)) :
    (∑ j ∈ J, (logDistance a j.2)⁻¹) ≤ shiftFactor * ∑' j, latticeKernel j := by
  calc
    _ ≤ ∑ j ∈ J, shiftFactor * latticeKernel (shiftDyad a j) :=
      Finset.sum_le_sum fun j _ => inv_logDistance_le ha j
    _ = shiftFactor * ∑ j ∈ J.map (shiftDyad a), latticeKernel j := by
      rw [Finset.mul_sum, Finset.sum_map]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (latticeKernel_summable.sum_le_tsum _ fun j _ => latticeKernel_nonneg j) shiftFactor_pos.le

private theorem inv_min_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (min x y)⁻¹ ≤ x⁻¹ + y⁻¹ := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hy.le)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (inv_nonneg.mpr hx.le)

/-- A single multiplier works simultaneously for all finite subsets of
both literal dyad lists and all positive locations of the moving centers. -/
theorem oneDateDyadFlagWeight_normalization :
    ∃ W₀ > 0, ∀ {B μ : ℝ}, 0 < B → 0 < μ → ∀ J : Finset (Bool × ℕ),
      (∀ j ∈ J, 0 < W₀ * oneDateDyadFlagWeight B μ j) ∧
      (∑ j ∈ J, (W₀ * oneDateDyadFlagWeight B μ j)⁻¹) ≤ 1 := by
  let C := shiftFactor * ∑' j, latticeKernel j
  let W₀ := 1 + 3 * C
  have hC : 0 ≤ C := mul_nonneg shiftFactor_pos.le (tsum_nonneg latticeKernel_nonneg)
  have hW₀ : 0 < W₀ := by dsimp [W₀]; positivity
  refine ⟨W₀, hW₀, ?_⟩
  intro B μ hB hμ J
  refine ⟨fun j _ => mul_pos hW₀ (oneDateDyadFlagWeight_pos B μ j), ?_⟩
  have ha : 0 < oneDateCrossover B := Real.rpow_pos_of_pos hB _
  have hsum :
      (∑ j ∈ J, (oneDateDyadFlagWeight B μ j)⁻¹) ≤ 3 * C := by
    calc
      _ ≤ ∑ j ∈ J, ((logDistance 1 j.2)⁻¹ +
          ((logDistance μ j.2)⁻¹ + (logDistance (oneDateCrossover B) j.2)⁻¹)) := by
        apply Finset.sum_le_sum
        intro j _
        exact (inv_min_le_add (logDistance_pos ..)
          (lt_min (logDistance_pos ..) (logDistance_pos ..))).trans
          (add_le_add_right (inv_min_le_add (logDistance_pos ..) (logDistance_pos ..)) _)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        have h1 := sum_inv_logDistance_le (a := 1) zero_lt_one J
        have h2 := sum_inv_logDistance_le hμ J
        have h3 := sum_inv_logDistance_le ha J
        change _ ≤ C at h1 h2 h3
        linarith only [h1, h2, h3]
  simp_rw [mul_inv_rev, mul_comm _ W₀⁻¹, ← Finset.mul_sum]
  calc
    _ ≤ W₀⁻¹ * (3 * C) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW₀.le)
    _ ≤ W₀⁻¹ * W₀ := mul_le_mul_of_nonneg_left (by dsimp [W₀]; linarith) (inv_nonneg.mpr hW₀.le)
    _ = 1 := inv_mul_cancel₀ hW₀.ne'

/-- The same weights leave half of the reciprocal allowance for a
finite spectral complement, whose weight can be one before scaling. -/
theorem oneDateDyadFlagWeight_normalization_with_remainder :
    ∃ W ≥ 2, ∀ {B μ : ℝ}, 0 < B → 0 < μ → ∀ J : Finset (Bool × ℕ),
      (∑ j ∈ J, (W * oneDateDyadFlagWeight B μ j)⁻¹) ≤ 1/2 := by
  obtain ⟨W₀, hW₀, h₀⟩ := oneDateDyadFlagWeight_normalization
  refine ⟨2 * (1 + W₀), by linarith, ?_⟩
  intro B μ hB hμ J
  have hEntry (j : Bool × ℕ) :
      (2 * (1 + W₀) * oneDateDyadFlagWeight B μ j)⁻¹ ≤
        (1/2) * (W₀ * oneDateDyadFlagWeight B μ j)⁻¹ := by
    have hw := oneDateDyadFlagWeight_pos B μ j
    rw [mul_assoc, mul_inv_rev, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hW₀ hw)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hw.le)) (by norm_num)
  calc
    _ ≤ ∑ j ∈ J, (1/2) * (W₀ * oneDateDyadFlagWeight B μ j)⁻¹ :=
      Finset.sum_le_sum fun j _ => hEntry j
    _ ≤ 1/2 := by
      rw [← Finset.mul_sum]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₀ hB hμ J).2 (by norm_num : (0:ℝ) ≤ 1/2)

/-- The separate entropy comparison uses a geometric prior on the same
two lists. Their full mass is `2/3`, counting both initial dyads. -/
theorem oneDateDyadReciprocalSquares (J : Finset (Bool × ℕ)) :
    (∑ j ∈ J, 1 / (4 * ((2 : ℝ) ^ j.2) ^ 2)) ≤ 2 / 3 := by
  let q (b : Bool) (n : ℕ) := (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n
  have hq (j : Bool × ℕ) : 0 ≤ q j.1 j.2 := by unfold q; positivity
  have hgeo : ‖(1 / 4 : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun j : Bool × ℕ => q j.1 j.2) :=
    (summable_prod_of_nonneg hq).mpr
      ⟨fun _ => (summable_geometric_of_norm_lt_one hgeo).mul_left _, Summable.of_finite⟩
  have hsum (b : Bool) : (∑' n : ℕ, q b n) = 1 / 3 := by
    dsimp only [q]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hgeo]
    norm_num
  have hterm (j : Bool × ℕ) : 1 / (4 * ((2 : ℝ) ^ j.2) ^ 2) = q j.1 j.2 := by
    unfold q
    rw [one_div_pow, ← pow_mul, Nat.mul_comm j.2 2, pow_mul]
    norm_num [div_mul_div_comm]
    ring
  simp_rw [hterm]
  calc
    _ ≤ ∑' j : Bool × ℕ, q j.1 j.2 := hs.sum_le_tsum J fun j _ => hq j
    _ = 2 / 3 := by
      rw [hs.tsum_prod]
      simp_rw [hsum]
      norm_num [tsum_fintype, Finset.sum_const, Fintype.card_bool]

end QG.Scalar.Laboratory
