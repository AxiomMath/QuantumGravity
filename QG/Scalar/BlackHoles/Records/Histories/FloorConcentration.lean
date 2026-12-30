import QG.Scalar.BlackHoles.Records.Histories.PathDiscrepancy
import Mathlib.Analysis.ODE.DiscreteGronwall

/-! Conditional exponential moments and concentration for the stopped classical record law. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable (t : Schedule F d R s₀)

/-- The centered value of a contact increment at its actual incoming level. -/
def contactCentered (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) : ℝ :=
  Z u s k - ∑ l : Fin (s₀ + 1), contactLaw t u s l.val * Z u s l

theorem contactCentered_mean_zero (hR : 0 < R) (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (u : t.Port) {s : ℕ} (hs : s ≤ s₀) :
    ∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactCentered t Z u s k = 0 := by
  simp only [contactCentered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    contactLaw_sum t hR u hs, one_mul, sub_self]

private theorem exp_le_linear_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
  have hsq : x ^ 2 ≤ x ^ 2 * Real.exp |x| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (sq_nonneg x)
  by_cases h : |x| ≤ 1
  · have ht := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le h)
    linarith
  by_cases hx : 0 ≤ x
  · have h₁ : 1 ≤ x ^ 2 := by
      rw [abs_of_nonneg hx, not_le] at h
      nlinarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos x).le
    rw [abs_of_nonneg hx]
    linarith
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have he' : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx'
    rw [abs_of_nonpos hx', not_le] at h
    nlinarith

/-- A conditional weighted second exponential moment controls the contact Laplace transform. -/
theorem contactCentered_exp_le (hR : 0 < R) (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (u : t.Port) {s : ℕ} (hs : s ≤ s₀) {c b θ : ℝ} (hθ : |θ| ≤ c)
    (hmoment : ∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      ((contactCentered t Z u s k) ^ 2 * Real.exp (c * |contactCentered t Z u s k|)) ≤ b) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * Real.exp (θ * contactCentered t Z u s k))
      ≤ Real.exp (θ ^ 2 * b) := by
  let X := contactCentered t Z u s
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  have hTaylor (k : Fin (s₀ + 1)) : Real.exp (θ * X k) ≤
      1 + θ * X k + θ ^ 2 * (X k ^ 2 * Real.exp (c * |X k|)) := by
    apply (exp_le_linear_add_sq_mul_exp_abs _).trans
    rw [mul_pow, mul_assoc, abs_mul]
    gcongr
  have hcenter : ∑ k, p k * X k = 0 := contactCentered_mean_zero t hR Z u hs
  have hnorm : ∑ k, p k = 1 := contactLaw_sum t hR u hs
  calc
    _ ≤ ∑ k, p k * (1 + θ * X k + θ ^ 2 * (X k ^ 2 * Real.exp (c * |X k|))) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hTaylor k) (contactLaw_nonneg t hR u s k.val)
    _ = 1 + θ ^ 2 * ∑ k, p k * (X k ^ 2 * Real.exp (c * |X k|)) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_one]
      simp_rw [mul_left_comm (_ : ℝ) θ, mul_left_comm (_ : ℝ) (θ ^ 2), ← Finset.mul_sum]
      rw [hnorm, hcenter, mul_zero, add_zero]
    _ ≤ 1 + θ ^ 2 * b := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hmoment (sq_nonneg θ)) 1
    _ ≤ _ := by rw [add_comm 1]; exact Real.add_one_le_exp (θ ^ 2 * b)

/-- The centered sum through depth `m`, suppressing all terms after the level
first becomes less than `floor`. The exit step itself is included. -/
def stoppedContactSum (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (floor : ℕ) (π : Path t) (m : ℕ) : ℝ :=
  ∑ u : t.Port, if u.val < m ∧ floor ≤ prior t π u.val then
    contactCentered t Z u (prior t π u.val) (π u) else 0

private theorem finSum_port_succ (f : t.Port → ℝ) (u : t.Port) :
    (∑ j : t.Port, if j.val < u.val + 1 then f j else 0) =
      (∑ j : t.Port, if j.val < u.val then f j else 0) + f u := by
  have h (j : t.Port) : (if j.val < u.val + 1 then f j else 0) =
      (if j.val < u.val then f j else 0) + (if j = u then f u else 0) := by
    by_cases hj : j = u
    · subst j
      simp
    · have hv : j.val ≠ u.val := fun e => hj (Fin.ext e)
      simp only [ite_eq_right hj, add_zero, show j.val < u.val + 1 ↔ j.val < u.val by omega]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem floor_pathLaw_succ (π : Path t) (u : t.Port) :
    pathLaw t π (u.val + 1) =
      pathLaw t π u.val * contactLaw t u (prior t π u.val) (π u).val := by
  let p (j : t.Port) := contactLaw t j (prior t π j.val) (π j).val
  have h (j : t.Port) : (if j.val < u.val + 1 then p j else 1) =
      (if j.val < u.val then p j else 1) * (if j = u then p u else 1) := by
    by_cases hj : j = u
    · subst j
      simp
    · have hv : j.val ≠ u.val := fun e => hj (Fin.ext e)
      simp only [ite_eq_right hj, mul_one, show j.val < u.val + 1 ↔ j.val < u.val by omega]
  change (∏ j, if j.val < u.val + 1 then p j else 1) =
    (∏ j, if j.val < u.val then p j else 1) * p u
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem floor_pathLaw_shift (π : Path t) (u : t.Port) (k : Fin (s₀ + 1)) :
    pathLaw t (π + Pi.single u k) u.val = pathLaw t π u.val := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < u.val
  · rw [ite_eq_left hj, ite_eq_left hj, prior_single t π u k hj.le, Pi.add_apply,
      Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
  · simp only [ite_eq_right hj]

private theorem stoppedContactSum_succ (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (floor : ℕ) (π : Path t) (u : t.Port) :
    stoppedContactSum t Z floor π (u.val + 1) = stoppedContactSum t Z floor π u.val +
      if floor ≤ prior t π u.val then contactCentered t Z u (prior t π u.val) (π u) else 0 := by
  simp only [stoppedContactSum, ite_and]
  exact finSum_port_succ t _ u

private theorem stoppedContactSum_shift (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (floor : ℕ) (π : Path t) (u : t.Port) (k : Fin (s₀ + 1)) {m : ℕ} (hm : m ≤ u.val) :
    stoppedContactSum t Z floor (π + Pi.single u k) m = stoppedContactSum t Z floor π m := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · rw [prior_single t π u k (hj.le.trans hm), Pi.add_apply,
      Pi.single_eq_of_ne (ne_of_lt (show j < u from hj.trans_le hm)), add_zero]
  · simp only [hj, false_and, ite_false]

private def stoppedContactExpPrefix (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (floor cutoff : ℕ) (θ : ℝ) (m : ℕ) : ℝ :=
  ∑ π : Path t, pathLaw t π m * Real.exp (θ * stoppedContactSum t Z floor π (min m cutoff))

set_option maxHeartbeats 800000 in
private theorem stoppedContactExpPrefix_step (hR : 0 < R)
    (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (floor cutoff : ℕ) (u : t.Port) {θ b : ℝ}
    (hb : 0 ≤ b)
    (hcontact : ∀ s, floor ≤ s → s ≤ s₀ →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        Real.exp (θ * contactCentered t Z u s k)) ≤ Real.exp (θ ^ 2 * b)) :
    (s₀ + 1 : ℝ) * stoppedContactExpPrefix t Z floor cutoff θ (u.val + 1) ≤
      Real.exp (θ ^ 2 * b) * stoppedContactExpPrefix t Z floor cutoff θ u.val := by
  let A (s : ℕ) (k : Fin (s₀ + 1)) :=
    if u.val < cutoff ∧ floor ≤ s then contactCentered t Z u s k else 0
  let g (π : Path t) := pathLaw t π u.val *
    Real.exp (θ * stoppedContactSum t Z floor π (min u.val cutoff))
  let G (π : Path t) := pathLaw t π (u.val + 1) *
    Real.exp (θ * stoppedContactSum t Z floor π (min (u.val + 1) cutoff))
  have hs (π : Path t) : stoppedContactSum t Z floor π (min (u.val + 1) cutoff) =
      stoppedContactSum t Z floor π (min u.val cutoff) + A (prior t π u.val) (π u) := by
    by_cases hu : u.val < cutoff
    · rw [Nat.min_eq_left (Nat.succ_le_of_lt hu), Nat.min_eq_left hu.le, stoppedContactSum_succ]
      simp only [A, hu, true_and]
    · rw [Nat.min_eq_right (by omega : cutoff ≤ u.val + 1), Nat.min_eq_right (by omega : cutoff ≤ u.val)]
      simp only [A, hu, false_and, ite_false, add_zero]
  have hshift (π : Path t) (k : Fin (s₀ + 1)) :
      G (π + Pi.single u k) = g π * (contactLaw t u (prior t π u.val) (π u + k).val *
        Real.exp (θ * A (prior t π u.val) (π u + k))) := by
    dsimp only [G, g]
    rw [floor_pathLaw_succ, hs, floor_pathLaw_shift,
      stoppedContactSum_shift t Z floor π u k (Nat.min_le_left _ _), prior_single t π u k le_rfl,
      Pi.add_apply, Pi.single_eq_same, mul_add, Real.exp_add]
    ac_rfl
  have hlocal (π : Path t) :
      (∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val *
        Real.exp (θ * A (prior t π u.val) k)) ≤ Real.exp (θ ^ 2 * b) := by
    have hs₀ : prior t π u.val ≤ s₀ := Nat.sub_le _ _
    by_cases ha : u.val < cutoff ∧ floor ≤ prior t π u.val
    · simpa only [A, ite_eq_left ha] using hcontact (prior t π u.val) ha.2 hs₀
    · simp only [A, ite_eq_right ha, mul_zero, Real.exp_zero, mul_one, contactLaw_sum t hR u hs₀]
      exact Real.one_le_exp (mul_nonneg (sq_nonneg _) hb)
  change (s₀ + 1 : ℝ) * (∑ π : Path t, G π) ≤ Real.exp (θ ^ 2 * b) * ∑ π : Path t, g π
  calc
    _ = ∑ _ : Fin (s₀ + 1), ∑ π : Path t, G π := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    _ = ∑ k : Fin (s₀ + 1), ∑ π : Path t, G (π + Pi.single u k) := by
      exact Finset.sum_congr rfl fun k _ => (Equiv.sum_comp (Equiv.addRight (Pi.single u k : Path t)) G).symm
    _ = ∑ π : Path t, ∑ k : Fin (s₀ + 1), G (π + Pi.single u k) :=
      Finset.sum_comm (f := fun k π => G (π + Pi.single u k))
    _ ≤ ∑ π : Path t, g π * Real.exp (θ ^ 2 * b) := by
      refine Finset.sum_le_sum fun π _ => ?_
      simp only [hshift, ← Finset.mul_sum]
      have hshiftSum := Equiv.sum_comp (Equiv.addLeft (π u)) (fun k : Fin (s₀ + 1) =>
        contactLaw t u (prior t π u.val) k.val * Real.exp (θ * A (prior t π u.val) k))
      change (∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) (π u + k).val *
        Real.exp (θ * A (prior t π u.val) (π u + k))) = _ at hshiftSum
      rw [hshiftSum]
      exact mul_le_mul_of_nonneg_left (hlocal π)
        (mul_nonneg (pathLaw_nonneg t hR π _) (Real.exp_pos _).le)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private theorem floor_continuationCount_succ (u : t.Port) :
    continuationCount t u.val = (s₀ + 1) * continuationCount t (u.val + 1) := by
  have he : t.slots * t.rounds - u.val = t.slots * t.rounds - (u.val + 1) + 1 := by
    have := u.isLt
    omega
  rw [continuationCount, continuationCount, he, pow_succ, mul_comm]

/-- Successive conditioning on the actual contact law bounds the Laplace transform
of the stopped sum under the full path law, for any specified cutoff. -/
theorem stoppedContactSum_exp_le (hR : 0 < R)
    (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (floor cutoff : ℕ)
    (b : t.Port → ℝ) (hb : ∀ u, 0 ≤ b u) {c θ : ℝ} (hθ : |θ| ≤ c)
    (hmoment : ∀ u s, floor ≤ s → s ≤ s₀ →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t Z u s k ^ 2 * Real.exp (c * |contactCentered t Z u s k|))) ≤ b u)
    (hcutoff : cutoff ≤ t.slots * t.rounds) :
    (∑ π : Path t, probability t π * Real.exp (θ * stoppedContactSum t Z floor π cutoff)) ≤
      Real.exp (θ ^ 2 * ∑ u : t.Port, b u) := by
  let B (m : ℕ) := ∑ u : t.Port, if u.val < m then b u else 0
  have hp (m : ℕ) (hm : m ≤ t.slots * t.rounds) :
      stoppedContactExpPrefix t Z floor cutoff θ m ≤ continuationCount t m * Real.exp (θ ^ 2 * B m) := by
    induction m with
    | zero =>
      simp only [stoppedContactExpPrefix, Nat.zero_min, stoppedContactSum, Nat.not_lt_zero,
        false_and, ite_false, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one,
        B, pathLaw_sum t hR (Nat.zero_le (t.slots * t.rounds)), le_rfl]
    | succ m ih =>
      let u : t.Port := ⟨m, hm⟩
      change stoppedContactExpPrefix t Z floor cutoff θ (u.val + 1) ≤
        continuationCount t (u.val + 1) * Real.exp (θ ^ 2 * B (u.val + 1))
      apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < s₀ + 1)).mp
      calc
        _ ≤ Real.exp (θ ^ 2 * b u) * stoppedContactExpPrefix t Z floor cutoff θ u.val :=
          stoppedContactExpPrefix_step t hR Z floor cutoff u (hb u)
            (fun s hf hs => contactCentered_exp_le t hR Z u hs hθ (hmoment u s hf hs))
        _ ≤ Real.exp (θ ^ 2 * b u) * (continuationCount t u.val * Real.exp (θ ^ 2 * B u.val)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm)) (Real.exp_pos _).le
        _ = _ := by
          rw [← mul_assoc, mul_comm (Real.exp _) (continuationCount _ _), mul_assoc, ← Real.exp_add,
            ← mul_add, add_comm (b u), ← finSum_port_succ t b u, floor_continuationCount_succ, mul_assoc]
  simpa only [stoppedContactExpPrefix, Nat.min_eq_right hcutoff, pathLaw_full, B, Fin.isLt, ite_true,
    continuationCount, Nat.sub_self, pow_zero, one_mul] using hp (t.slots * t.rounds) le_rfl

/-- The probability of an event under the full classical history law. -/
def pathEventWeight (E : Path t → Prop) : ℝ :=
  ∑ π : Path t, if E π then probability t π else 0

theorem pathEventWeight_mono (hR : 0 < R) {E G : Path t → Prop}
    (h : ∀ π, probability t π ≠ 0 → E π → G π) : pathEventWeight t E ≤ pathEventWeight t G := by
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hπ : probability t π = 0
  · simp only [hπ, ite_self, le_rfl]
  · by_cases he : E π
    · simp only [ite_eq_left he, ite_eq_left (h π hπ he), le_rfl]
    · simp only [ite_eq_right he]
      split_ifs
      · exact path_probability_nonneg t hR π
      · rfl

private theorem pathEventWeight_exists_le {ι : Type*} [Fintype ι] (hR : 0 < R)
    (E : ι → Path t → Prop) :
    pathEventWeight t (fun π => ∃ i, E i π) ≤ ∑ i, pathEventWeight t (E i) := by
  simp only [pathEventWeight]
  rw [Finset.sum_comm (f := fun i π => if E i π then probability t π else 0)]
  refine Finset.sum_le_sum fun π _ => ?_
  have hnonneg (i : ι) : 0 ≤ if E i π then probability t π else 0 := by
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl
  by_cases h : ∃ i, E i π
  · obtain ⟨i, hi⟩ := h
    rw [ite_eq_left ⟨i, hi⟩]
    have heq : probability t π = (if E i π then probability t π else 0) := by rw [ite_eq_left hi]
    exact heq.trans_le (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => hnonneg i

private theorem pathEventWeight_abs_le (hR : 0 < R) (X : Path t → ℝ) {θ a v : ℝ}
    (hθ : 0 ≤ θ)
    (hpos : (∑ π, probability t π * Real.exp (θ * X π)) ≤ Real.exp v)
    (hneg : (∑ π, probability t π * Real.exp (-θ * X π)) ≤ Real.exp v) :
    pathEventWeight t (fun π => a ≤ |X π|) ≤ 2 * Real.exp (v - θ * a) := by
  have hpoint (π : Path t) :
      (if a ≤ |X π| then probability t π else 0) ≤
        Real.exp (-(θ * a)) * (probability t π * Real.exp (θ * X π) +
          probability t π * Real.exp (-θ * X π)) := by
    have hπ := path_probability_nonneg t hR π
    have hp : 0 ≤ probability t π * Real.exp (θ * X π) := mul_nonneg hπ (Real.exp_pos _).le
    have hn : 0 ≤ probability t π * Real.exp (-θ * X π) := mul_nonneg hπ (Real.exp_pos _).le
    by_cases ha : a ≤ |X π|
    · rw [ite_eq_left ha]
      rcases le_abs.mp ha with ha | ha
      · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hθ)
        calc
          _ = Real.exp (-(θ * a)) * (probability t π * Real.exp (θ * a)) := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left he hπ).trans (le_add_of_nonneg_right hn)) (Real.exp_pos _).le
      · have he : Real.exp (θ * a) ≤ Real.exp (-θ * X π) := Real.exp_le_exp.mpr (by
          rw [neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left ha hθ)
        calc
          _ = Real.exp (-(θ * a)) * (probability t π * Real.exp (θ * a)) := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left he hπ).trans (le_add_of_nonneg_left hp)) (Real.exp_pos _).le
    · rw [ite_eq_right ha]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hp hn)
  calc
    _ ≤ ∑ π, Real.exp (-(θ * a)) * (probability t π * Real.exp (θ * X π) +
      probability t π * Real.exp (-θ * X π)) := Finset.sum_le_sum fun π _ => hpoint π
    _ ≤ Real.exp (-(θ * a)) * (Real.exp v + Real.exp v) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hpos hneg) (Real.exp_pos _).le
    _ = _ := by rw [← two_mul, mul_left_comm, ← Real.exp_add, add_comm (-(θ * a)), ← sub_eq_add_neg]

/-- A two-sided finite-prefix maximum bound for stopped sums under the classical path law. -/
theorem stoppedContactSum_max_le (hR : 0 < R)
    (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (floor horizon : ℕ)
    (horizon_le : horizon ≤ t.slots * t.rounds)
    (b : t.Port → ℝ) (hb : ∀ u, 0 ≤ b u) {c θ a : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ c)
    (hmoment : ∀ u s, floor ≤ s → s ≤ s₀ →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t Z u s k ^ 2 * Real.exp (c * |contactCentered t Z u s k|))) ≤ b u) :
    pathEventWeight t (fun π => ∃ m : Fin (horizon + 1), a ≤ |stoppedContactSum t Z floor π m.val|) ≤
      (horizon + 1 : ℝ) * (2 * Real.exp (θ ^ 2 * (∑ u : t.Port, b u) - θ * a)) := by
  have hlocal (m : Fin (horizon + 1)) :
      pathEventWeight t (fun π => a ≤ |stoppedContactSum t Z floor π m.val|) ≤
        2 * Real.exp (θ ^ 2 * (∑ u : t.Port, b u) - θ * a) := by
    have hm : m.val ≤ t.slots * t.rounds := (Nat.le_of_lt_succ m.isLt).trans horizon_le
    have hp := stoppedContactSum_exp_le t hR Z floor m.val b hb (by rwa [abs_of_nonneg hθ₀]) hmoment hm
    have hn := stoppedContactSum_exp_le t hR Z floor m.val b hb
      (show |-θ| ≤ c by simpa only [abs_neg, abs_of_nonneg hθ₀] using hθ) hmoment hm
    exact pathEventWeight_abs_le t hR _ hθ₀ hp (by simpa only [neg_sq] using hn)
  refine (pathEventWeight_exists_le t hR _).trans ?_
  exact (Finset.sum_le_sum fun m _ => hlocal m).trans_eq (by simp)

/-- With a linear bound on the sum of the moment constants, the prefix maximum
has the Gaussian exponent on the range allowed by the conditional moment. -/
theorem stoppedContactSum_max_le_gaussian (hR : 0 < R)
    (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (floor horizon : ℕ)
    (horizon_le : horizon ≤ t.slots * t.rounds) (b : t.Port → ℝ) (hb : ∀ u, 0 ≤ b u)
    {c K N q : ℝ} (hK : 0 < K) (hq : 0 ≤ q) (hqc : q ≤ 2 * K * c)
    (hsum : (∑ u : t.Port, b u) ≤ K * N)
    (hmoment : ∀ u s, floor ≤ s → s ≤ s₀ →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t Z u s k ^ 2 * Real.exp (c * |contactCentered t Z u s k|))) ≤ b u) :
    pathEventWeight t (fun π => ∃ m : Fin (horizon + 1), q * N ≤ |stoppedContactSum t Z floor π m.val|) ≤
      (horizon + 1 : ℝ) * (2 * Real.exp (-(q ^ 2 * N / (4 * K)))) := by
  have hθ : q / (2 * K) ≤ c := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm c] using hqc)
  refine (stoppedContactSum_max_le t hR Z floor horizon horizon_le b hb (by positivity) hθ hmoment).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (q / (2 * K)) ^ 2 * (K * N) - q / (2 * K) * (q * N) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) _
    _ = _ := by field_simp; ring

/-- Mass or energy increment in the units specified by the weight of one mass level. -/
def contactLevelIncrement (scale : ℝ) (u : t.Port) (_ : ℕ) (k : Fin (s₀ + 1)) : ℝ :=
  -scale * (k.val * t.freq u : ℕ)

/-- The accumulated contact means evaluated at the actual incoming levels. -/
def contactMeanPrefix (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (π : Path t) (m : ℕ) : ℝ :=
  ∑ u : t.Port, if u.val < m then
    ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * Z u (prior t π u.val) k else 0

theorem stoppedContactSum_level_eq (scale : ℝ) (floor : ℕ) (π : Path t)
    (hπ : probability t π ≠ 0) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (habove : ∀ j < m, floor ≤ prior t π j) :
    scale * (prior t π m : ℝ) = scale * s₀ +
      (stoppedContactSum t (contactLevelIncrement t scale) floor π m +
        contactMeanPrefix t (contactLevelIncrement t scale) π m) := by
  induction m with
  | zero =>
    simp only [prior_zero, stoppedContactSum, contactMeanPrefix, Nat.not_lt_zero, false_and, ite_false,
      Finset.sum_const_zero, add_zero]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    let Z := contactLevelIncrement t scale
    let x := stoppedContactSum t Z floor π u.val
    let y := contactMeanPrefix t Z π u.val
    have hp : contactLaw t u (prior t π u.val) (π u).val ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mp hπ _ (Finset.mem_univ u)
    have hsupport := contactLaw_support t u hp
    have hprev : scale * (prior t π u.val : ℝ) = scale * s₀ + (x + y) :=
      ih (Nat.le_of_succ_le hm) (fun j hj => habove j (hj.trans (Nat.lt_succ_self _)))
    change _ = scale * s₀ + (stoppedContactSum t Z floor π (u.val + 1) +
      contactMeanPrefix t Z π (u.val + 1))
    rw [prior_succ t π u, Nat.cast_sub hsupport, stoppedContactSum_succ,
      ite_eq_left (habove u.val (Nat.lt_succ_self _))]
    have hmean : contactMeanPrefix t Z π (u.val + 1) = y +
        ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * Z u (prior t π u.val) k :=
      finSum_port_succ t _ u
    rw [hmean, mul_sub, hprev]
    change _ = scale * s₀ + ((x + contactCentered t Z u (prior t π u.val) (π u)) + _)
    simp only [contactCentered, Z, contactLevelIncrement]
    ring

/-- A path reaching below the floor must have a large stopped fluctuation if
the drift estimate gives a margin at each candidate first exit with quiet preceding prefixes. -/
theorem pathEventWeight_belowFloor_le (hR : 0 < R) {scale a : ℝ} (hscale : 0 < scale)
    (floor horizon : ℕ) (horizon_le : horizon ≤ t.slots * t.rounds)
    (hmargin : ∀ (π : Path t) (m : ℕ), m ≤ horizon → probability t π ≠ 0 →
      (∀ j < m, floor ≤ prior t π j) →
      (∀ j < m, |stoppedContactSum t (contactLevelIncrement t scale) floor π j| < a) →
      scale * floor + a ≤ scale * s₀ + contactMeanPrefix t (contactLevelIncrement t scale) π m) :
    pathEventWeight t (fun π => prior t π horizon < floor) ≤
      pathEventWeight t (fun π => ∃ m : Fin (horizon + 1),
        a ≤ |stoppedContactSum t (contactLevelIncrement t scale) floor π m.val|) := by
  refine pathEventWeight_mono t hR fun π hπ hbelow => ?_
  let P (m : ℕ) := prior t π m < floor
  have hex : ∃ m, P m := ⟨horizon, hbelow⟩
  let m := Nat.find hex
  have hm : m ≤ horizon := Nat.find_min' hex hbelow
  have hcross : prior t π m < floor := Nat.find_spec hex
  have habove (j : ℕ) (hj : j < m) : floor ≤ prior t π j :=
    le_of_not_gt (Nat.find_min hex hj)
  by_contra hno
  have hsmall (j : ℕ) (hj : j ≤ horizon) :
      |stoppedContactSum t (contactLevelIncrement t scale) floor π j| < a :=
    lt_of_not_ge fun hj' => hno ⟨⟨j, Nat.lt_succ_of_le hj⟩, hj'⟩
  have hgood := hmargin π m hm hπ habove (fun j hj => hsmall j (hj.le.trans hm))
  have hexact := stoppedContactSum_level_eq t scale floor π hπ (hm.trans horizon_le) habove
  have hmom := (abs_lt.mp (hsmall m hm)).1
  have hlt := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hcross : (prior t π m : ℝ) < floor) hscale
  linarith

/-- The rounded dimension ratio that bounds the pre-transmission occupation tail. -/
theorem dimensionRatio_survival_le (hR : 0 < R) {s a : ℕ} (ha : a ≤ s) :
    (D d R (s - a) : ℝ) / D d R s ≤
      2 * Real.exp (-d.rate * massLevel d R s * massLevel d R a) := by
  let E := massLevel d R s
  let e := massLevel d R a
  let r := d.rate
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have he : 0 ≤ e := mul_nonneg (Nat.cast_nonneg _) hg.le
  have heE : e ≤ E := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hg.le
  have hr : 0 ≤ r := d.positive.2.2.2.2.2.1.le
  have hsub : massLevel d R (s - a) = E - e := by
    simp only [massLevel, E, e, Nat.cast_sub ha, sub_mul]
  have hfloor : Real.exp (r * E ^ 2) / 2 ≤ (D d R s : ℝ) := by
    have hm : (1 : ℝ) ≤ ⌊Real.exp (r * E ^ 2)⌋₊ := by
      exact_mod_cast (Nat.le_floor (n := 1)
        (by simpa only [Nat.cast_one] using Real.one_le_exp (mul_nonneg hr (sq_nonneg E))))
    change _ ≤ (⌊Real.exp (r * E ^ 2)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one (Real.exp (r * E ^ 2))]
  have hnum : (D d R (s - a) : ℝ) ≤ Real.exp (r * (E - e) ^ 2) := by
    change (⌊Real.exp (r * (massLevel d R (s - a)) ^ 2)⌋₊ : ℝ) ≤ _
    rw [hsub]
    exact Nat.floor_le (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (r * (E - e) ^ 2) / D d R s :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ ≤ Real.exp (r * (E - e) ^ 2) / (Real.exp (r * E ^ 2) / 2) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hfloor
    _ = 2 * Real.exp (r * (E - e) ^ 2 - r * E ^ 2) := by
      rw [Real.exp_sub]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      change r * (E - e) ^ 2 - r * E ^ 2 ≤ -r * E * e
      have h := mul_nonneg hr (mul_nonneg he (sub_nonneg.mpr heE))
      nlinarith

private theorem multiplicity_sum_Icc (hR : 0 < R) {s j k : ℕ} (hj : 0 < j)
    (hk : k * j ≤ s) :
    (∑ n ∈ Finset.Icc k (s / j), (multiplicity d R s j n : ℝ)) = D d R (s - k * j) := by
  let m := s / j
  let f (n : ℕ) := if n ≤ m then (D d R (s - n * j) : ℝ) else 0
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc k m) : (multiplicity d R s j n : ℝ) = f n - f (n + 1) := by
    have hn' := (Finset.mem_Icc.mp hn).2
    have hjn := (Nat.le_div_iff_mul_le hj).mp hn'
    by_cases hnxt : n + 1 ≤ m
    · have hjnxt := (Nat.le_div_iff_mul_le hj).mp hnxt
      have hmono := dimension_mono d hR
        (Nat.sub_le_sub_left (Nat.mul_le_mul_right j (Nat.le_succ n)) s)
      simp only [Driven.multiplicity, f, ite_eq_left hjn, ite_eq_left hjnxt, ite_eq_left hn',
        ite_eq_left hnxt, Nat.cast_sub hmono]
    · have hjnxt : ¬ (n + 1) * j ≤ s := fun h => hnxt ((Nat.le_div_iff_mul_le hj).mpr h)
      simp only [Driven.multiplicity, f, ite_eq_left hjn, ite_eq_right hjnxt, ite_eq_left hn',
        ite_eq_right hnxt, Nat.sub_zero, sub_zero]
  have hkm : k ≤ m := (Nat.le_div_iff_mul_le hj).mpr hk
  change (∑ n ∈ Finset.Icc k m, (multiplicity d R s j n : ℝ)) = _
  rw [Finset.sum_congr rfl hterm, ← Finset.Ico_succ_right_eq_Icc]
  change (∑ n ∈ Finset.Ico k (m + 1), (f n - f (n + 1))) = _
  rw [Finset.sum_Ico_eq_sub (fun n => f n - f (n + 1)) (hkm.trans (Nat.le_succ _)),
    Finset.sum_range_sub', Finset.sum_range_sub']
  simp only [f, Nat.not_succ_le_self, ite_false, sub_zero, ite_eq_left hkm]
  ring

private theorem binomialProbability_le_one {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T ≤ 1)
    {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * T ^ k * (1 - T) ^ (n - k) ≤ 1 := by
  let b (i : ℕ) := T ^ i * (1 - T) ^ (n - i) * (n.choose i : ℝ)
  have hnonneg (i : ℕ) : 0 ≤ b i := by
    exact mul_nonneg (mul_nonneg (pow_nonneg hT₀ _) (pow_nonneg (sub_nonneg.mpr hT₁) _))
      (Nat.cast_nonneg _)
  calc
    _ = b k := by dsimp [b]; ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), b i :=
      Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    _ = _ := by dsimp only [b]; rw [← add_pow, add_sub_cancel, one_pow]

/-- The actual thinned contact probability at a nonexceptional reachable level
is bounded by the incoming occupation survival ratio. -/
theorem contactLaw_le_dimensionRatio (hR : 0 < R) (u : t.Port) {s k : ℕ}
    (hs : s ≠ 0) (he : ¬ exception t u s) (hk : k * t.freq u ≤ s) :
    contactLaw t u s k ≤ (D d R (s - k * t.freq u) : ℝ) / D d R s := by
  let j := t.freq u
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree (massLevel d R s * massLevel d R j)
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hmassPos (a : ℕ) (ha : 0 < a) : 0 < massLevel d R a :=
    mul_pos (Nat.cast_pos.mpr ha) hg
  have hT : 0 < T ∧ T ≤ 1 := QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high
    (mul_pos (hmassPos s (Nat.pos_of_ne_zero hs)) (hmassPos j hj))
  rw [contactLaw, ite_eq_right hs, ite_eq_right he]
  change (∑ n ∈ Finset.Icc k (s / j), (multiplicity d R s j n : ℝ) / D d R s *
    n.choose k * T ^ k * (1 - T) ^ (n - k)) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.Icc k (s / j), (multiplicity d R s j n : ℝ) / D d R s := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hβ := binomialProbability_le_one hT.1.le hT.2 (Finset.mem_Icc.mp hn).1
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hβ
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq (mul_one _)
    _ = _ := by rw [← Finset.sum_div, multiplicity_sum_Icc hR hj hk]

/-- Point probabilities at an ordinary contact obey the exponential occupation estimate.
The case of an occupation outside the available mass contributes zero. -/
theorem contactLaw_le_survival (hR : 0 < R) (u : t.Port) {s k : ℕ}
    (hs : s ≠ 0) (he : ¬ exception t u s) :
    contactLaw t u s k ≤
      2 * Real.exp (-d.rate * massLevel d R s * massLevel d R (k * t.freq u)) := by
  by_cases hk : k * t.freq u ≤ s
  · exact (contactLaw_le_dimensionRatio t hR u hs he hk).trans (dimensionRatio_survival_le hR hk)
  · have hz : contactLaw t u s k = 0 := by
      by_contra hn
      exact hk (contactLaw_support t u hn)
    rw [hz]
    positivity

private theorem exp_le_one_add_mul_exp (x : ℝ) : Real.exp x ≤ 1 + x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith

/-- A single bound on the raw first and second exponential moments controls centering. -/
theorem contactCentered_secondExp_le (hR : 0 < R) (Z : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (u : t.Port) {s : ℕ} (hs : s ≤ s₀) {c A : ℝ} (hc : 0 ≤ c)
    (hraw : (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      ((|Z u s k| + |Z u s k| ^ 2) * Real.exp (c * |Z u s k|))) ≤ A) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      (contactCentered t Z u s k ^ 2 * Real.exp (c * |contactCentered t Z u s k|))) ≤
      2 * Real.exp (c * A) * (A + A ^ 2 * (1 + c * A)) := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let z := Z u s
  let y (k : Fin (s₀ + 1)) := |z k|
  let e (k : Fin (s₀ + 1)) := Real.exp (c * y k)
  let μ := ∑ k, p k * z k
  have hn (k : Fin (s₀ + 1)) : 0 ≤ p k := contactLaw_nonneg t hR u s k.val
  have hp : ∑ k, p k = 1 := contactLaw_sum t hR u hs
  have hy (k : Fin (s₀ + 1)) : 0 ≤ y k := abs_nonneg _
  have he (k : Fin (s₀ + 1)) : 1 ≤ e k := Real.one_le_exp (mul_nonneg hc (hy k))
  have hfirst : |μ| ≤ A := calc
    _ ≤ ∑ k, |p k * z k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * ((y k + y k ^ 2) * e k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (hn k)]
      apply mul_le_mul_of_nonneg_left _ (hn k)
      change y k ≤ _
      calc
        _ ≤ y k * e k := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (he k) (hy k)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le
    _ ≤ _ := hraw
  have hsecond : (∑ k, p k * (y k ^ 2 * e k)) ≤ A := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hraw
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hy k)) (Real.exp_pos _).le) (hn k)
  have hE : (∑ k, p k * e k) ≤ 1 + c * A := calc
    _ ≤ ∑ k, p k * (1 + c * ((y k + y k ^ 2) * e k)) := by
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hn k)
      refine (exp_le_one_add_mul_exp (c * y k)).trans ?_
      rw [mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le) hc) 1
    _ = 1 + c * ∑ k, p k * ((y k + y k ^ 2) * e k) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
      simp_rw [mul_left_comm (_ : ℝ) c, ← Finset.mul_sum]
      rw [hp]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hraw hc) 1
  have hpoint (k : Fin (s₀ + 1)) :
      (z k - μ) ^ 2 * Real.exp (c * |z k - μ|) ≤
        (2 * Real.exp (c * A)) * (y k ^ 2 * e k + A ^ 2 * e k) := by
    have hdet : |z k - μ| ≤ y k + A := (abs_sub _ _).trans (add_le_add_right hfirst (y k))
    have hsq : (z k - μ) ^ 2 ≤ 2 * (y k ^ 2 + A ^ 2) := by
      have hpow := pow_le_pow_left₀ (abs_nonneg (z k - μ)) hdet 2
      rw [sq_abs] at hpow
      nlinarith [sq_nonneg (y k - A)]
    have hexp : Real.exp (c * |z k - μ|) ≤ e k * Real.exp (c * A) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdet hc)
    calc
      _ ≤ (2 * (y k ^ 2 + A ^ 2)) * (e k * Real.exp (c * A)) :=
        mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ k, p k * ((2 * Real.exp (c * A)) * (y k ^ 2 * e k + A ^ 2 * e k)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (hn k)
    _ = 2 * Real.exp (c * A) * ((∑ k, p k * (y k ^ 2 * e k)) + A ^ 2 * (∑ k, p k * e k)) := by
      have hterm (k : Fin (s₀ + 1)) : p k * ((2 * Real.exp (c * A)) *
          (y k ^ 2 * e k + A ^ 2 * e k)) =
          (2 * Real.exp (c * A)) * (p k * (y k ^ 2 * e k) + A ^ 2 * (p k * e k)) := by ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hsecond (mul_le_mul_of_nonneg_left hE (sq_nonneg _))) (by positivity)

private theorem polynomial_le_exp_mul {x β : ℝ} (hx : 0 ≤ x) (hβ : 0 < β) :
    x + x ^ 2 ≤ (β⁻¹ + 2 / β ^ 2) * Real.exp (β * x) := by
  have hlin : x ≤ β⁻¹ * Real.exp (β * x) := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hβ).2
    linarith [Real.add_one_le_exp (β * x)]
  have hquad : x ^ 2 ≤ (2 / β ^ 2) * Real.exp (β * x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hβ)).2
    have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hβ.le hx)
    rw [mul_pow] at he
    nlinarith
  rw [add_mul]
  exact add_le_add hlin hquad

private theorem finite_occupation_exp_sum_le (n : ℕ) {r ν δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hν : δ ≤ ν) :
    (∑ k : Fin (n + 1), if k.val = 0 then 0 else Real.exp (-r * ((k.val : ℝ) * ν))) ≤
      Real.exp (-r * ν) / (1 - Real.exp (-r * δ)) := by
  let Q := Real.exp (-r * ν)
  let Q₀ := Real.exp (-r * δ)
  have hQQ₀ : Q ≤ Q₀ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hν (neg_nonpos.mpr hr.le))
  have hQ₀ : Q₀ < 1 := Real.exp_lt_one_iff.mpr (by
    rw [neg_mul]
    exact neg_lt_zero.mpr (mul_pos hr hδ))
  have hQ : Q < 1 := hQQ₀.trans_lt hQ₀
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k = 0 then 0 else Real.exp (-r * ((k : ℝ) * ν))),
    Finset.sum_range_succ']
  simp only [ite_true, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  have hterm (k : ℕ) : Real.exp (-r * (((k + 1 : ℕ) : ℝ) * ν)) = Q * Q ^ k := by
    rw [show -r * (((k + 1 : ℕ) : ℝ) * ν) = -r * ν + (k : ℝ) * (-r * ν) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  change Q * (∑ k ∈ Finset.range n, Q ^ k) ≤ Q / (1 - Q₀)
  have hsum : (∑ k ∈ Finset.range n, Q ^ k) ≤ 1 / (1 - Q) := by
    apply (le_div_iff₀ (sub_pos.mpr hQ)).mpr
    have heq := geom_sum_mul Q n
    have hp := pow_nonneg (Real.exp_pos (-r * ν)).le n
    change 0 ≤ Q ^ n at hp
    nlinarith
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← one_div]
  exact hsum.trans (div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hQ₀) (sub_le_sub_left hQQ₀ _))

/-- The schedule visits each line and positive frequency once per round.
The total of any exponential frequency budget is at most a fixed constant per round. -/
theorem contactFrequency_exp_sum_le {r : ℝ} (hr : 0 < r) :
    (∑ u : t.Port, Real.exp (-r * (d.δ * (t.freq u : ℝ)))) ≤
      (t.rounds : ℝ) * (d.list.card : ℝ) * (Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ))) := by
  let e : Fin t.rounds × Fin t.slots ≃ t.Port :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))
  let f (j : ℕ) := Real.exp (-r * (d.δ * (j : ℝ)))
  have hindex (i : Fin t.rounds × Fin t.slots) : t.index (e i) = i.2 := by
    apply Fin.ext
    change (i.2.val + t.slots * i.1.val) % t.slots = i.2.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2.isLt]
  have hsum : (∑ u : t.Port, f (t.freq u)) = (t.rounds : ℝ) * (∑ i : Fin t.slots, f (t.j i)) := by
    rw [← Equiv.sum_comp e (fun u => f (t.freq u)), Fintype.sum_prod_type]
    simp only [Schedule.freq, hindex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hslot : (∑ i : Fin t.slots, f (t.j i)) =
      ∑ p ∈ d.list ×ˢ Finset.Icc 1 (jMax d R), f p.2 := by
    refine Finset.sum_bij (fun i _ => (t.line i, t.j i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      have h := t.whole.mapsTo (Set.mem_univ i)
      exact Finset.mem_product.mpr ⟨h.1, Finset.mem_Icc.mpr h.2⟩
    · intro i _ j _ h
      exact t.whole.injOn (Set.mem_univ i) (Set.mem_univ j) h
    · intro p hp
      have hp' := Finset.mem_product.mp hp
      obtain ⟨i, _, hi⟩ := t.whole.surjOn
        (show p ∈ (d.list : Set Null.ModeIndex) ×ˢ Set.Icc 1 (jMax d R) from
          ⟨hp'.1, Finset.mem_Icc.mp hp'.2⟩)
      exact ⟨i, Finset.mem_univ _, hi⟩
  have hgeom : (∑ j ∈ Finset.Icc 1 (jMax d R), f j) ≤
      Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ)) := by
    have hIcc : Finset.Icc 1 (jMax d R) = (Finset.range (jMax d R + 1)).filter (fun k => k ≠ 0) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hIcc, Finset.sum_filter]
    simp only [ite_not]
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => if j = 0 then 0 else f j)]
    simpa only [f, mul_comm d.δ] using finite_occupation_exp_sum_le (jMax d R) hr d.positive.2.1 le_rfl
  change (∑ u : t.Port, f (t.freq u)) ≤ _
  rw [hsum, hslot, Finset.sum_product]
  change (t.rounds : ℝ) * (∑ _x ∈ d.list, ∑ j ∈ Finset.Icc 1 (jMax d R), f j) ≤ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

private theorem weighted_centering_bound_decay {c A z : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    2 * Real.exp (c * (A * z)) * (A * z + (A * z) ^ 2 * (1 + c * (A * z))) ≤
      (2 * Real.exp (c * A) * (A + A ^ 2 * (1 + c * A))) * z := by
  have hAz : A * z ≤ A := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz₁ hA
  have hsq : (A * z) ^ 2 ≤ A ^ 2 * z := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hz₁)]) (sq_nonneg _)
  calc
    _ ≤ 2 * Real.exp (c * A) * (A * z + A ^ 2 * z * (1 + c * A)) := by
      gcongr
    _ = _ := by ring

/-- The actual unscaled mass-coordinate increment has a centered second exponential
moment that decays exponentially in the slot frequency, uniformly above a mass floor. -/
theorem contactLevelCentered_secondExp_decay_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t (contactLevelIncrement t d.δ) u s k ^ 2 *
          Real.exp (c * |contactCentered t (contactLevelIncrement t d.δ) u s k|))) ≤
        B * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  let β := q / 4
  let r := q / 2
  let C := 2 * (β⁻¹ + 2 / β ^ 2)
  let A := C / (1 - Real.exp (-r * d.δ))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < d.δ := d.positive.2.1
  have hden : 0 < 1 - Real.exp (-r * d.δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hr hδ)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := div_nonneg hC hden.le
  refine ⟨2 * Real.exp (c * A) * (A + A ^ 2 * (1 + c * A)), by positivity, ?_⟩
  intro F R s₀ t hR u s hs hs₀ he hqlevel
  let ν := d.δ * (t.freq u : ℝ)
  let Z := contactLevelIncrement t d.δ
  let z := Real.exp (-r * ν)
  have hfreq : (1 : ℝ) ≤ t.freq u := by
    exact_mod_cast (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hν : d.δ ≤ ν := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfreq hδ.le
  have hz₀ : 0 ≤ z := (Real.exp_pos _).le
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
    (hδ.le.trans hν))
  have hx (k : Fin (s₀ + 1)) : |Z u s k| = (k.val : ℝ) * ν := by
    change |-d.δ * (k.val * t.freq u : ℕ)| = _
    rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hδ.le (Nat.cast_nonneg _)), Nat.cast_mul]
    dsimp only [ν]
    ring
  have hraw (k : Fin (s₀ + 1)) :
      contactLaw t u s k.val * ((|Z u s k| + |Z u s k| ^ 2) * Real.exp (c * |Z u s k|)) ≤
        C * (if k.val = 0 then 0 else Real.exp (-r * ((k.val : ℝ) * ν))) := by
    rw [hx]
    by_cases hk : k.val = 0
    · simp only [hk, Nat.cast_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, le_rfl,
        ite_true]
    rw [ite_eq_right hk]
    let x := (k.val : ℝ) * ν
    have hx₀ : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (hδ.le.trans hν)
    have hxmass : x / R = massLevel d R (k.val * t.freq u) := by
      simp only [x, ν, massLevel, gap, Nat.cast_mul]
      ring
    have htail : contactLaw t u s k.val ≤ 2 * Real.exp (-q * x) := by
      refine (contactLaw_le_survival t hR u hs₀ he).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      rw [← hxmass, ← mul_div_assoc, mul_div_right_comm, neg_mul d.rate, neg_div, neg_mul]
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hqlevel hx₀)
    have hce : Real.exp (c * x) ≤ Real.exp (β * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx₀)
    change _ ≤ C * Real.exp (-r * x)
    calc
      _ ≤ (2 * Real.exp (-q * x)) * (((β⁻¹ + 2 / β ^ 2) * Real.exp (β * x)) *
          Real.exp (β * x)) := by
        exact mul_le_mul htail (mul_le_mul (polynomial_le_exp_mul hx₀ hβ) hce
          (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)
      _ = _ := by
        dsimp only [C]
        rw [show (2 * Real.exp (-q * x)) * (((β⁻¹ + 2 / β ^ 2) * Real.exp (β * x)) *
          Real.exp (β * x)) = 2 * (β⁻¹ + 2 / β ^ 2) *
            (Real.exp (-q * x) * (Real.exp (β * x) * Real.exp (β * x))) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        dsimp only [β, r]
        ring
  have hrawSum : (∑ k, contactLaw t u s k.val * ((|Z u s k| + |Z u s k| ^ 2) *
      Real.exp (c * |Z u s k|))) ≤ A * z := calc
    _ ≤ ∑ k, C * (if k.val = 0 then 0 else Real.exp (-r * ((k.val : ℝ) * ν))) :=
      Finset.sum_le_sum fun k _ => hraw k
    _ ≤ C * (z / (1 - Real.exp (-r * d.δ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (finite_occupation_exp_sum_le s₀ hr hδ hν) hC
    _ = _ := by dsimp only [A]; ring
  exact (contactCentered_secondExp_le t hR Z u hs hc₀ hrawSum).trans
    (weighted_centering_bound_decay hc₀ hA hz₀ hz₁)

theorem contactLevelCentered_secondExp_decay (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t (contactLevelIncrement t d.δ) u s k ^ 2 *
          Real.exp (c * |contactCentered t (contactLevelIncrement t d.δ) u s k|))) ≤
        B * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  obtain ⟨B, hB, hbound⟩ := contactLevelCentered_secondExp_decay_uniform (d := d) hq hc₀ hc
  exact ⟨B, hB, hbound t hR⟩

/-- The classical below-floor probability has a Gaussian bound once the
deterministic comparison keeps the predictable mass above the floor by the stated margin. -/
theorem pathEventWeight_belowFloor_gaussian_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      (∀ (π : Path t) (m : ℕ), m ≤ horizon → probability t π ≠ 0 →
        (∀ j < m, floor ≤ prior t π j) →
        (∀ j < m, |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j| < η * N) →
        d.δ * floor + η * N ≤ d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m) →
      pathEventWeight t (fun π => prior t π horizon < floor) ≤
        (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨B, hB, hbound⟩ := contactLevelCentered_secondExp_decay_uniform (d := d) hq hc₀ hc
  let r := q / 2
  let C := (d.list.card : ℝ) * (Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ)))
  let K := 1 + B * C
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < d.δ := d.positive.2.1
  have hden : 0 < 1 - Real.exp (-r * d.δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hr hδ)))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le hden.le)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro F R s₀ t hR floor horizon hh hd hqfloor N η hround hη hηc hmargin
  let b (u : t.Port) := B * Real.exp (-r * (d.δ * (t.freq u : ℝ)))
  have hmoment (u : t.Port) (s : ℕ) (hfs : floor ≤ s) (hs : s ≤ s₀) :=
    hbound t hR u s hs (by
      have hdim := hd.trans_le (dimension_mono d hR hfs)
      intro hz
      rw [hz, zeroLevel] at hdim
      exact (Nat.lt_irrefl _) hdim) (by
      intro he
      exact (Nat.not_lt_of_ge (he.2.2.2 ▸ dimension_mono d hR hfs)) hd) (by
      refine hqfloor.trans (div_le_div_of_nonneg_right ?_ hR.le)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfs) (div_pos hδ hR).le)
        d.positive.2.2.2.2.2.1.le)
  have hsum : (∑ u : t.Port, b u) ≤ K * N := calc
    _ ≤ B * ((t.rounds : ℝ) * C) := by
      simp only [b, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [C, ← mul_assoc] using contactFrequency_exp_sum_le t hr
    _ ≤ (B * C) * N := by
      rw [show B * ((t.rounds : ℝ) * C) = (B * C) * t.rounds by ring]
      exact mul_le_mul_of_nonneg_left hround (mul_nonneg hB hC)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      ((Nat.cast_nonneg t.rounds).trans hround)
  exact (pathEventWeight_belowFloor_le t hR hδ floor horizon hh hmargin).trans
    (stoppedContactSum_max_le_gaussian t hR (contactLevelIncrement t d.δ) floor horizon hh
      b (fun _ => mul_nonneg hB (Real.exp_pos _).le) hK hη hηc hsum hmoment)

theorem pathEventWeight_belowFloor_gaussian (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ q / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      (∀ (π : Path t) (m : ℕ), m ≤ horizon → probability t π ≠ 0 →
        (∀ j < m, floor ≤ prior t π j) →
        (∀ j < m, |stoppedContactSum t (contactLevelIncrement t d.δ) floor π j| < η * N) →
        d.δ * floor + η * N ≤ d.δ * s₀ + contactMeanPrefix t (contactLevelIncrement t d.δ) π m) →
      pathEventWeight t (fun π => prior t π horizon < floor) ≤
        (horizon + 1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4 * K)))) := by
  obtain ⟨K, hK, hbound⟩ := pathEventWeight_belowFloor_gaussian_uniform (d := d) hq hc₀ hc
  exact ⟨K, hK, hbound t hR⟩

/-- The surprisal of an emitted occupation. Its value on a zero-probability outcome is immaterial. -/
def contactSurprisalIncrement (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) : ℝ :=
  -Real.log (contactLaw t u s k.val)

private def surprisalWeighted (c p : ℝ) : ℝ :=
  p * ((|-Real.log p| + |-Real.log p| ^ 2) * Real.exp (c * |-Real.log p|))

private theorem surprisalWeighted_le_sqrt_exp {c p : ℝ} (hc : c ≤ 1 / 4) (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    surprisalWeighted c p ≤ 36 * Real.exp (Real.log p / 2) := by
  let x := -Real.log p
  have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos hp₀.le hp₁)
  have hp : p = Real.exp (-x) := by simp only [x, neg_neg, Real.exp_log hp₀]
  have hpoly : x + x ^ 2 ≤ 36 * Real.exp ((1 / 4 : ℝ) * x) := by
    convert polynomial_le_exp_mul hx (by norm_num : (0 : ℝ) < 1 / 4) using 1
    norm_num
  have hce : Real.exp (c * x) ≤ Real.exp ((1 / 4 : ℝ) * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx)
  change p * ((|x| + |x| ^ 2) * Real.exp (c * |x|)) ≤ 36 * Real.exp (Real.log p / 2)
  rw [abs_of_nonneg hx]
  calc
    _ ≤ p * ((36 * Real.exp ((1 / 4 : ℝ) * x)) * Real.exp ((1 / 4 : ℝ) * x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hpoly hce (Real.exp_pos _).le (by positivity)) hp₀.le
    _ = _ := by
      conv_lhs => rw [hp]
      rw [show Real.exp (-x) * ((36 * Real.exp ((1 / 4 : ℝ) * x)) * Real.exp ((1 / 4 : ℝ) * x)) =
        36 * (Real.exp (-x) * (Real.exp ((1 / 4 : ℝ) * x) * Real.exp ((1 / 4 : ℝ) * x))) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      dsimp only [x]
      ring

private theorem surprisalWeighted_le_deficit {c p : ℝ} (hc : c ≤ 1 / 4) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    surprisalWeighted c p ≤ 72 * (1 - p) := by
  by_cases hpz : p = 0
  · norm_num [hpz, surprisalWeighted]
  have hp : 0 < p := lt_of_le_of_ne hp₀ (Ne.symm hpz)
  have hlog := Real.log_nonpos hp₀ hp₁
  by_cases hsmall : p ≤ 1 / 2
  · have he : Real.exp (Real.log p / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hh := surprisalWeighted_le_sqrt_exp hc hp hp₁
    nlinarith
  let x := -Real.log p
  have hx : 0 ≤ x := neg_nonneg.mpr hlog
  have hxp : x ≤ 2 * (1 - p) := by
    have hy := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hy
    refine hy.trans ?_
    rw [show p⁻¹ - 1 = (1 - p) / p by field_simp]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (show 0 ≤ 2 * p - 1 by linarith)]
  have hx1 : x ≤ 1 := by linarith
  have he : p * Real.exp (c * x) ≤ 1 := by
    rw [show p = Real.exp (-x) by simp only [x, neg_neg, Real.exp_log hp], ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hx (show 0 ≤ 1 - c by linarith)])
  change p * ((|x| + |x| ^ 2) * Real.exp (c * |x|)) ≤ _
  rw [abs_of_nonneg hx, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (add_nonneg hx (sq_nonneg x))).trans ?_
  rw [mul_one]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]

/-- The actual surprisal increment obeys the same conditional exponential moment
decay in the frequency, without requiring a positive lower bound on the probabilities. -/
theorem contactSurprisalCentered_secondExp_decay_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t (contactSurprisalIncrement t) u s k ^ 2 *
          Real.exp (c * |contactCentered t (contactSurprisalIncrement t) u s k|))) ≤
        B * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  let r := q / 2
  let C : ℝ := 144 + 36 * Real.exp 1
  let A := C / (1 - Real.exp (-r * d.δ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < d.δ := d.positive.2.1
  have hden : 0 < 1 - Real.exp (-r * d.δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hr hδ)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := div_nonneg hC hden.le
  refine ⟨2 * Real.exp (c * A) * (A + A ^ 2 * (1 + c * A)), by positivity, ?_⟩
  intro F R s₀ t hR u s hs hs₀ he hqlevel
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let ν := d.δ * (t.freq u : ℝ)
  let z := Real.exp (-r * ν)
  let D₀ := 1 - Real.exp (-r * d.δ)
  have hfreq : (1 : ℝ) ≤ t.freq u := by
    exact_mod_cast (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hν : d.δ ≤ ν := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hfreq hδ.le
  have hz₀ : 0 ≤ z := (Real.exp_pos _).le
  have hz₁ : z ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (hδ.le.trans hν))
  have hp (k : Fin (s₀ + 1)) : 0 ≤ p k := contactLaw_nonneg t hR u s k.val
  have hnorm : ∑ k, p k = 1 := contactLaw_sum t hR u hs
  have hp₁ (k : Fin (s₀ + 1)) : p k ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ _)).trans_eq hnorm
  let e (k : Fin (s₀ + 1)) := Real.exp (-r * ((k.val : ℝ) * ν))
  have htail (k : Fin (s₀ + 1)) : p k ≤ 2 * Real.exp (-q * ((k.val : ℝ) * ν)) := by
    let x := (k.val : ℝ) * ν
    have hx₀ : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (hδ.le.trans hν)
    have hxmass : x / R = massLevel d R (k.val * t.freq u) := by
      simp only [x, ν, massLevel, gap, Nat.cast_mul]
      ring
    refine (contactLaw_le_survival t hR u hs₀ he).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [← hxmass, ← mul_div_assoc, mul_div_right_comm, neg_mul d.rate, neg_div, neg_mul]
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hqlevel hx₀)
  have hpositive (k : Fin (s₀ + 1)) : surprisalWeighted c (p k) ≤ (36 * Real.exp 1) * e k := by
    by_cases hk : p k = 0
    · rw [hk, surprisalWeighted, zero_mul]
      exact mul_nonneg (by positivity) (Real.exp_pos _).le
    have hk₀ := lt_of_le_of_ne (hp k) (Ne.symm hk)
    have hlog : Real.log (p k) ≤ 2 - q * ((k.val : ℝ) * ν) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hk₀, sub_eq_add_neg, Real.exp_add, ← neg_mul]
      exact (htail k).trans (mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 2]) (Real.exp_pos _).le)
    refine (surprisalWeighted_le_sqrt_exp hc hk₀ (hp₁ k)).trans ?_
    dsimp only [e]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    dsimp only [r]
    linarith
  have heSum : (∑ k : Fin s₀, e k.succ) ≤ z / D₀ := by
    have h := finite_occupation_exp_sum_le s₀ hr hδ hν
    rw [Fin.sum_univ_succ] at h
    simpa only [e, z, D₀, Fin.val_zero, ite_true, zero_add, Fin.val_succ, Nat.succ_ne_zero, ite_false] using h
  have hdeficit : 1 - p 0 ≤ 2 * (z / D₀) := by
    rw [Fin.sum_univ_succ] at hnorm
    have hh : (∑ k : Fin s₀, p k.succ) ≤ 2 * (z / D₀) := calc
      _ ≤ ∑ k : Fin s₀, 2 * e k.succ := by
        refine Finset.sum_le_sum fun k _ => (htail k.succ).trans ?_
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by dsimp only [r]; linarith)
          (mul_nonneg (Nat.cast_nonneg _) (hδ.le.trans hν))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left heSum (by norm_num)
    linarith
  have hraw : (∑ k : Fin (s₀ + 1), surprisalWeighted c (p k)) ≤ A * z := by
    rw [Fin.sum_univ_succ]
    calc
      _ ≤ 72 * (1 - p 0) + ∑ k : Fin s₀, (36 * Real.exp 1) * e k.succ :=
        add_le_add (surprisalWeighted_le_deficit hc (hp 0) (hp₁ 0))
          (Finset.sum_le_sum fun k _ => hpositive k.succ)
      _ ≤ 72 * (2 * (z / D₀)) + (36 * Real.exp 1) * (z / D₀) := by
        rw [← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hdeficit (by norm_num))
          (mul_le_mul_of_nonneg_left heSum (by positivity))
      _ = _ := by dsimp only [A, C, D₀]; ring
  exact (contactCentered_secondExp_le t hR (contactSurprisalIncrement t) u hs hc₀ hraw).trans
    (weighted_centering_bound_decay hc₀ hA hz₀ hz₁)

theorem contactSurprisalCentered_secondExp_decay (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : t.Port) (s : ℕ), s ≤ s₀ → s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
        (contactCentered t (contactSurprisalIncrement t) u s k ^ 2 *
          Real.exp (c * |contactCentered t (contactSurprisalIncrement t) u s k|))) ≤
        B * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  obtain ⟨B, hB, hbound⟩ := contactSurprisalCentered_secondExp_decay_uniform (d := d) hq hc₀ hc
  exact ⟨B, hB, hbound t hR⟩

/-- A prefix drift comparison with nonnegative Lipschitz weights supplies
the deterministic margin at a candidate first exit. The fluctuation at the
candidate exit may be large, since quietness is used only at earlier prefixes. -/
theorem contactLevel_driftMargin_of_prefixEstimate {scale a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (floor : ℕ) (π : Path t) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (hπ : probability t π ≠ 0) (habove : ∀ j < m, floor ≤ prior t π j)
    (hquiet : ∀ j < m, |stoppedContactSum t (contactLevelIncrement t scale) floor π j| < a)
    (reference L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j)
    (hcompare : ∀ j ≤ m,
      |scale * s₀ + contactMeanPrefix t (contactLevelIncrement t scale) π j - reference j| ≤
        ε + ∑ i ∈ Finset.range j, L i * |scale * (prior t π i : ℝ) - reference i|)
    (href : scale * floor + (a + ε) * Real.exp (∑ j ∈ Finset.range m, L j) ≤ reference m) :
    scale * floor + a ≤ scale * s₀ + contactMeanPrefix t (contactLevelIncrement t scale) π m := by
  let Z := contactLevelIncrement t scale
  let dist (i : ℕ) := |scale * (prior t π i : ℝ) - reference i|
  let v (j : ℕ) := a + ε + ∑ i ∈ Finset.range (min j m), L i * dist i
  have hv (j : ℕ) : 0 ≤ v j := add_nonneg (add_nonneg ha hε)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hL i) (abs_nonneg _))
  have hd (j : ℕ) (hj : j < m) : dist j ≤ v j := by
    have he := stoppedContactSum_level_eq t scale floor π hπ (hj.le.trans hm)
      (fun i hi => habove i (hi.trans hj))
    have hs := hquiet j hj
    have hh := hcompare j hj.le
    dsimp only [dist, v]
    rw [Nat.min_eq_left hj.le, he]
    have heq : scale * s₀ + (stoppedContactSum t Z floor π j + contactMeanPrefix t Z π j) -
        reference j = stoppedContactSum t Z floor π j +
          (scale * s₀ + contactMeanPrefix t Z π j - reference j) := by ring
    change |scale * s₀ + (stoppedContactSum t Z floor π j + contactMeanPrefix t Z π j) -
      reference j| ≤ _
    rw [heq]
    linarith [abs_add_le (stoppedContactSum t Z floor π j)
      (scale * s₀ + contactMeanPrefix t Z π j - reference j)]
  have hstep (j : ℕ) (_ : 0 ≤ j) : v (j + 1) ≤ (1 + L j) * v j + 0 := by
    rw [add_zero]
    by_cases hj : j < m
    · have heq : v (j + 1) = v j + L j * dist j := by
        simp only [v, Nat.min_eq_left (Nat.succ_le_of_lt hj), Nat.min_eq_left hj.le,
          Finset.sum_range_succ, add_assoc]
      rw [heq, add_mul, one_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hd j hj) (hL j)) _
    · have heq : v (j + 1) = v j := by
        simp only [v, Nat.min_eq_right (by omega : m ≤ j + 1), Nat.min_eq_right (by omega : m ≤ j)]
      rw [heq, add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg (hL j) (hv j))
  have hG := discrete_gronwall (b := fun _ => 0) (hv 0) hstep
    (fun j _ => hL j) (fun _ _ => le_rfl) (Nat.zero_le m)
  have hbound : v m ≤ (a + ε) * Real.exp (∑ j ∈ Finset.range m, L j) := by
    simpa only [v, Nat.zero_min, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero,
      Nat.Ico_zero_eq_range] using hG
  have hlast' : reference m - (scale * s₀ + contactMeanPrefix t Z π m) ≤ v m - a := by
    have hh := (neg_le_abs _).trans (hcompare m le_rfl)
    dsimp only [v, dist]
    rw [Nat.min_self]
    dsimp only [Z]
    linarith
  dsimp only [Z] at hlast'
  linarith

end QG.Scalar.Records
