import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration
import QG.Scalar.BlackHoles.Records.Histories.HistoryIteration
import QG.Scalar.BlackHoles.Records.Histories.HistoryTrace

/-! The marginal of the full numerical history law on a prescribed prefix. -/

noncomputable section
open scoped Classical ComplexOrder MatrixOrder

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

theorem pathLaw_prefix_congr {π π' : Path t} {m : ℕ}
    (h : ∀ j : t.Port, j.val < m → π j = π' j) : pathLaw t π m = pathLaw t π' m := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · have hp := prior_eq_of_prefix_agrees t (fun i hi => h i (hi.trans hj))
    simp only [ite_eq_left hj, hp, h j hj]
  · simp [hj]

private theorem pathLaw_weighted_sum_succ (hR : 0 < R) (u : t.Port) (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → f π = f π') :
    (s₀ + 1 : ℝ) * (∑ π : Path t, pathLaw t π (u.val + 1) * f π) =
      ∑ π : Path t, pathLaw t π u.val * f π := by
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hstep (π : Path t) : pathLaw t π (u.val + 1) =
      pathLaw t π u.val * contactLaw t u (prior t π u.val) (π u).val :=
    historyWeight_succ t (fun u' s k => contactLaw t u' s k.val) π u
  have hshift (k : Fin (s₀ + 1)) (π : Path t) :
      pathLaw t (shift k π) (u.val + 1) * f (shift k π) =
        (pathLaw t π u.val * f π) * contactLaw t u (prior t π u.val) (π u + k).val := by
    have hp (j : t.Port) (hj : j.val < u.val) : (shift k π) j = π j := by
      change π j + (Pi.single u k : Path t) j = π j
      rw [Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
    rw [hstep, pathLaw_prefix_congr t hp, prior_eq_of_prefix_agrees t hp, hf _ _ hp]
    change _ * contactLaw t u _ (π u + (Pi.single u k : Path t) u).val * _ = _
    rw [Pi.single_eq_same, mul_right_comm]
  calc
    _ = ∑ _ : Fin (s₀ + 1), ∑ π : Path t, pathLaw t π (u.val + 1) * f π := by simp
    _ = ∑ k : Fin (s₀ + 1), ∑ π : Path t, pathLaw t (shift k π) (u.val + 1) * f (shift k π) := by
      exact Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [hshift, ← Finset.mul_sum]
      have hsum := Equiv.sum_comp (Equiv.addLeft (π u))
        (fun k => contactLaw t u (prior t π u.val) k.val)
      change (∑ k, contactLaw t u (prior t π u.val) (π u + k).val) = _ at hsum
      rw [hsum, contactLaw_sum t hR u (s := prior t π u.val) (Nat.sub_le _ _), mul_one]

/-- Any real function of the first `m` occupations has the same expectation
under the full path law and under the prefix law divided by the number of
unused continuations. -/
theorem fullProbability_prefix_expectation (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → f π = f π') :
    (∑ π : Path t, probability t π * f π) =
      (∑ π : Path t, pathLaw t π m * f π) / continuationCount t m := by
  let A (n : ℕ) := ∑ π : Path t, pathLaw t π n * f π
  have hcount (n : ℕ) : 0 < continuationCount t n := by unfold continuationCount; positivity
  have hconst (n : ℕ) (hn : n ≤ t.slots * t.rounds) (hmn : m ≤ n) :
      A n / continuationCount t n = A m / continuationCount t m := by
    induction n with
    | zero =>
      have hmzero : m = 0 := Nat.eq_zero_of_le_zero hmn
      rw [hmzero]
    | succ n ih =>
      by_cases he : m = n + 1
      · rw [he]
      · have hmn' : m ≤ n := by omega
        let u : t.Port := ⟨n, hn⟩
        have hstep : (s₀ + 1 : ℝ) * A (n + 1) = A n :=
          pathLaw_weighted_sum_succ t hR u f (fun π π' h => hf π π' fun j hj => h j (hj.trans_le hmn'))
        have hc : continuationCount t n = (s₀ + 1 : ℝ) * continuationCount t (n + 1) := by
          have he' : t.slots * t.rounds - n = t.slots * t.rounds - (n + 1) + 1 := by omega
          unfold continuationCount
          rw [he', pow_succ, mul_comm]
        calc
          _ = A n / continuationCount t n := by
            apply (div_eq_div_iff (hcount (n + 1)).ne' (hcount n).ne').mpr
            rw [hc, ← hstep]
            ring
          _ = _ := ih (Nat.le_of_succ_le hn) hmn'
  simpa only [A, pathLaw_full, continuationCount, Nat.sub_self, pow_zero, div_one] using
    hconst (t.slots * t.rounds) le_rfl hm

/-- The event version of the full-path marginal, for any prefix event. -/
theorem pathEventWeight_eq_prefix (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (E : Path t → Prop)
    (hE : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → (E π ↔ E π')) :
    pathEventWeight t E = (∑ π : Path t, if E π then pathLaw t π m else 0) / continuationCount t m := by
  have he := fullProbability_prefix_expectation t hR hm (fun π => if E π then (1 : ℝ) else 0)
    (fun π π' h => if_congr (hE π π' h) rfl rfl)
  simpa only [pathEventWeight, mul_ite, mul_one, mul_zero] using he

/-- The numerical mass below a floor is the same full-history event measured
by the stopped-law concentration bound and the omitted prefix mass. -/
theorem pathEventWeight_belowFloor_eq_prefix (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    pathEventWeight t (fun π => prior t π m < floor) =
      (∑ π : Path t, if floor ≤ prior t π m then 0 else pathLaw t π m) / continuationCount t m := by
  have he := pathEventWeight_eq_prefix t hR hm (fun π => prior t π m < floor)
    (fun π π' h => by rw [prior_eq_of_prefix_agrees t h])
  rw [he]
  apply congrArg (· / continuationCount t m)
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : floor ≤ prior t π m <;> simp [h, Nat.not_lt.mpr, Nat.lt_of_not_ge]

/-- The full mixed-state discrepancy after adding the actual numerical
below-floor event. -/
theorem matrixHistoryDiscrepancy_full_le_event (hR : 0 < R) (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    matrixHistoryDiscrepancy t z ρ m 0 ≤ 2 * matrixHistoryDiscrepancy t z ρ m floor +
      2 * pathEventWeight t (fun π => prior t π m < floor) := by
  rw [pathEventWeight_belowFloor_eq_prefix t hR hm floor]
  exact matrixHistoryDiscrepancy_full_le t hR z ρ hρ ht hm floor

end QG.Scalar.Records
