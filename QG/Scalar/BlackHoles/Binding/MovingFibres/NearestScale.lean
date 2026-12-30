import QG.Canonical.BlackHoles.BodyPlacement

/-! The integer fourth-power scale used for the actual moving filling
and marker. A tie selects the smaller minimizing scale. -/

noncomputable section

namespace QG.Scalar.Binding

open QG.Canonical.BodyPlacement (nearestScale)

private theorem fourthRoot_power {m : ℝ} (hm : 0 ≤ m) :
    Real.sqrt (Real.sqrt m) ^ 4 = m := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg m), Real.sq_sqrt hm]

private theorem scale_rounding {m : ℝ} (hm : 0 ≤ m) :
    let n := ⌊Real.sqrt (Real.sqrt m)⌋₊
    (n : ℝ) ^ 4 ≤ m ∧ m < ((n + 1 : ℕ) : ℝ) ^ 4 := by
  let q := Real.sqrt (Real.sqrt m)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hn : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  have hs : q < ((⌊q⌋₊ + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one q
  change (⌊q⌋₊ : ℝ) ^ 4 ≤ m ∧ m < ((⌊q⌋₊ + 1 : ℕ) : ℝ) ^ 4
  have hpow : q ^ 4 = m := fourthRoot_power hm
  rw [← hpow]
  exact ⟨pow_le_pow_left₀ (by positivity) hn 4, pow_lt_pow_left₀ hs hq (by decide)⟩

/-- The canonical infimum is attained at a closest fourth power. The
formula selects the lower one whenever the two distances agree. -/
theorem nearestScale_eq {m : ℝ} (hm : 0 ≤ m) :
    let n := ⌊Real.sqrt (Real.sqrt m)⌋₊
    let lo := (n : ℝ) ^ 4
    let hi := ((n + 1 : ℕ) : ℝ) ^ 4
    nearestScale m = if m - lo ≤ hi - m then lo else hi := by
  let n := ⌊Real.sqrt (Real.sqrt m)⌋₊
  let lo := (n : ℝ) ^ 4
  let hi := ((n + 1 : ℕ) : ℝ) ^ 4
  let s := if m - lo ≤ hi - m then lo else hi
  let S := {a : ℝ | ∃ j : ℕ, a = (j : ℝ) ^ 4 ∧ ∀ k : ℕ, |a - m| ≤ |(k : ℝ) ^ 4 - m|}
  change sInf S = s
  have ⟨hl, hh⟩ : lo ≤ m ∧ m < hi := scale_rounding hm
  have hlo (j : ℕ) (hj : j ≤ n) : (j : ℝ) ^ 4 ≤ lo :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj) 4
  have hhi (j : ℕ) (hj : n + 1 ≤ j) : hi ≤ (j : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj) 4
  have hdistL (j : ℕ) (hj : j ≤ n) : m - lo ≤ |(j : ℝ) ^ 4 - m| := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((hlo j hj).trans hl))]
    linarith [hlo j hj]
  have hdistH (j : ℕ) (hj : n + 1 ≤ j) : hi - m ≤ |(j : ℝ) ^ 4 - m| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hh.le.trans (hhi j hj)))]
    linarith [hhi j hj]
  have hsplit (j : ℕ) : j ≤ n ∨ n + 1 ≤ j := by omega
  by_cases hnear : m - lo ≤ hi - m
  · have hmemb : lo ∈ S := by
      refine ⟨n, rfl, fun j => ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub]
      exact (hsplit j).elim (hdistL j) (fun h => hnear.trans (hdistH j h))
    have hleast : IsLeast S lo := by
      refine ⟨hmemb, ?_⟩
      rintro _ ⟨j, rfl, hj⟩
      rcases hsplit j with h | h
      · have hdist := hj n
        rw [abs_of_nonpos (sub_nonpos.mpr ((hlo j h).trans hl)),
          abs_of_nonpos (sub_nonpos.mpr hl)] at hdist
        linarith
      · exact (hl.trans hh.le).trans (hhi j h)
    rw [hleast.csInf_eq, show s = lo from ite_eq_left hnear]
  · have hnear' := lt_of_not_ge hnear
    have hmemb : hi ∈ S := by
      refine ⟨n + 1, rfl, fun j => ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hh.le)]
      exact (hsplit j).elim (fun h => hnear'.le.trans (hdistL j h)) (hdistH j)
    have hleast : IsLeast S hi := by
      refine ⟨hmemb, ?_⟩
      rintro _ ⟨j, rfl, hj⟩
      rcases hsplit j with h | h
      · have hdist := hj (n + 1)
        rw [abs_of_nonneg (sub_nonneg.mpr hh.le)] at hdist
        exact False.elim ((hnear'.trans_le (hdistL j h)).not_ge hdist)
      · exact hhi j h
    rw [hleast.csInf_eq, show s = hi from ite_eq_right hnear]

theorem nearestScale_distance_le {m : ℝ} (hm : 1 ≤ m) :
    |nearestScale m - m| ≤ 15 * Real.sqrt (Real.sqrt m) ^ 3 := by
  let q := Real.sqrt (Real.sqrt m)
  let n := ⌊q⌋₊
  let lo := (n : ℝ) ^ 4
  let hi := ((n + 1 : ℕ) : ℝ) ^ 4
  have ⟨hl, hh⟩ : lo ≤ m ∧ m < hi := scale_rounding (zero_le_one.trans hm)
  have hn : (1 : ℝ) ≤ n := by
    have hnq : (1 : ℕ) ≤ ⌊q⌋₊ := Nat.le_floor (by
      simpa only [Nat.cast_one] using Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm))
    exact_mod_cast hnq
  have hnq : (n : ℝ) ≤ q := Nat.floor_le (Real.sqrt_nonneg _)
  have h₂ : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hn (sq_nonneg (n : ℝ))
  have h₁ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ n by positivity)
  have h₀ : (1 : ℝ) ≤ (n : ℝ) ^ 3 := hn.trans (h₁.trans h₂)
  have hstep : hi - lo ≤ 15 * q ^ 3 := calc
    hi - lo = 4 * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 + 4 * n + 1 := by
      dsimp [hi, lo]
      push_cast
      ring
    _ ≤ 15 * (n : ℝ) ^ 3 := by linarith
    _ ≤ 15 * q ^ 3 := by gcongr
  change |nearestScale m - m| ≤ 15 * q ^ 3
  rw [nearestScale_eq (zero_le_one.trans hm)]
  change |(if m - lo ≤ hi - m then lo else hi) - m| ≤ _
  split_ifs
  · rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hh.le)]
    linarith

end QG.Scalar.Binding
