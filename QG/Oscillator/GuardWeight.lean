import QG.Oscillator.GuardSymbol
import QG.Oscillator.Shifts

/-! The guarded occupation weight and its uniform one-step and growth bounds. -/

noncomputable section

namespace QG.Oscillator

variable {n : ℕ}

def guardValue (r s : ℕ) (b : ℝ) (l : ℕ) (m : Occupation n) : ℝ :=
  bandFactor r (level m) ^ 2 * ∏ i, guard1 s b l (m i)

def guardWeight (r s : ℕ) (b : ℝ) (l : ℕ) (γ : ℝ) (m : Occupation n) : ℝ :=
  shiftLevel m + γ * guardValue r s b l m

private theorem bandFactor_zero {r q : ℕ} (hq : q ≤ r) : bandFactor r q = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
  simp

private theorem bandFactor_one_le {r q : ℕ} (hq : r < q) : 1 ≤ bandFactor r q := by
  apply Finset.one_le_prod₀
  intro j hj
  have h : j + 1 ≤ q := by have := Finset.mem_range.mp hj; omega
  have hc : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h
  linarith

private theorem bandFactor_mono_step (r q : ℕ) : bandFactor r q ≤ bandFactor r (q + 1) := by
  by_cases hq : r < q
  · apply Finset.prod_le_prod₀
    · intro j hj
      have h : j ≤ q := by have := Finset.mem_range.mp hj; omega
      exact sub_nonneg.mpr (Nat.cast_le.mpr h)
    · intro j _
      push_cast
      linarith
  · rw [bandFactor_zero (le_of_not_gt hq)]
    by_cases h : q + 1 ≤ r
    · simp [bandFactor_zero h]
    · exact zero_le_one.trans (bandFactor_one_le (lt_of_not_ge h))

theorem guardValue_zero (r s : ℕ) (b : ℝ) (l : ℕ) (m : Occupation n) (hm : level m ≤ r) :
    guardValue r s b l m = 0 := by
  simp [guardValue, bandFactor_zero hm]

theorem guardValue_nonneg (r s : ℕ) {b : ℝ} (hb : 0 ≤ b) (l : ℕ) (m : Occupation n) :
    0 ≤ guardValue r s b l m :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (guard1_ge_one s hb l (m i)))

theorem guardValue_ge (r s : ℕ) {b : ℝ} (hb : 0 ≤ b) (l : ℕ) (m : Occupation n)
    (hm : r < level m) : (∏ i, guard1 s b l (m i)) ≤ guardValue r s b l m :=
  le_mul_of_one_le_left (Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (guard1_ge_one s hb l (m i))) (one_le_pow₀ (bandFactor_one_le hm))

theorem shiftLevel_le_guardWeight (r s : ℕ) {b γ : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (l : ℕ) (m : Occupation n) : shiftLevel m ≤ guardWeight r s b l γ m :=
  le_add_of_nonneg_right (mul_nonneg hγ (guardValue_nonneg r s hb l m))

theorem guardWeight_one_le (r s : ℕ) {b γ : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (l : ℕ) (m : Occupation n) : 1 ≤ guardWeight r s b l γ m :=
  (shiftLevel_one m).trans (shiftLevel_le_guardWeight r s hb hγ l m)

private theorem bandFactor_upper (r : ℕ) (m : Occupation n) :
    bandFactor r (level m) ^ 2 ≤ shiftLevel m ^ (2 * (r + 1)) := by
  by_cases hm : level m ≤ r
  · rw [bandFactor_zero hm, zero_pow (by decide : 2 ≠ 0)]
    exact pow_nonneg (shiftLevel_pos m).le _
  · have h : bandFactor r (level m) ≤ shiftLevel m ^ (r + 1) := by
      unfold bandFactor
      calc
        _ ≤ ∏ _ ∈ Finset.range (r + 1), shiftLevel m := by
          apply Finset.prod_le_prod₀
          · intro j hj
            exact sub_nonneg.mpr (Nat.cast_le.mpr ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans
              (le_of_lt (lt_of_not_ge hm))))
          · intro j _
            dsimp [shiftLevel]
            linarith [Nat.cast_nonneg (α := ℝ) j]
        _ = _ := by simp
    rw [Nat.mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans (bandFactor_one_le (lt_of_not_ge hm))) h _

private theorem guardValue_poly_growth (n r s : ℕ) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ (b : ℝ), 0 ≤ b → b ≤ 1 / 4 →
      ∀ (l : ℕ) (m : Occupation n), guardValue r s b l m ≤
        K * (shiftLevel m ^ (2 * (r + 1) + s * n) * growth (J * (n : ℝ) * b) m) := by
  obtain ⟨K, hK, hmode⟩ := radialEigen_upper (hbar := 1) one_pos 1 s
  obtain ⟨J, hJ, hguard⟩ := guard1_upper s
  refine ⟨K ^ n, J, by positivity, hJ, fun b hb hb' l m => ?_⟩
  have hG (i : Fin n) : guard1 s b l (m i) ≤ K * shiftLevel m ^ s * growth (J * b) m := by
    refine (hguard b hb hb' l (m i)).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (mul_nonneg hK.le (pow_nonneg (shiftLevel_pos m).le _)))
    · exact (hmode (m i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (coord_le_shiftLevel m i) _) hK.le)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (coord_le_shiftLevel m i)) (by positivity))
  have hprod : (∏ i, guard1 s b l (m i)) ≤ (K * shiftLevel m ^ s * growth (J * b) m) ^ n := by
    calc
      _ ≤ ∏ _ : Fin n, K * shiftLevel m ^ s * growth (J * b) m :=
        Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (guard1_ge_one s hb l (m i)))
          (fun i _ => hG i)
      _ = _ := by simp
  have hpow : growth (J * b) m ^ n = growth (J * (n : ℝ) * b) m := by
    rw [growth, growth, ← Real.exp_nat_mul]
    congr 1
    ring
  unfold guardValue
  refine (mul_le_mul (bandFactor_upper r m) hprod (Finset.prod_nonneg fun i _ =>
    zero_le_one.trans (guard1_ge_one s hb l (m i)))
    (pow_nonneg (shiftLevel_pos m).le _)).trans_eq ?_
  rw [mul_pow, mul_pow, hpow, ← pow_mul, pow_add]
  ring

/-- A sufficiently small coefficient in the guard leaves exponential growth
to spare, uniformly in the truncation degree. -/
theorem guardValue_growth (n r s : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧ b ≤ a ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (l : ℕ) (m : Occupation n), guardValue r s b l m ≤ C * growth a m := by
  obtain ⟨K, J, hK, hJ, hbound⟩ := guardValue_poly_growth n r s
  let b := min (1 / 4) (a / (2 * (1 + J * (n : ℝ))))
  have hb : 0 < b := by dsimp only [b]; positivity
  have hb₁ : b ≤ 1 / 4 := min_le_left _ _
  have hden : (1 : ℝ) ≤ 2 * (1 + J * (n : ℝ)) := by
    linarith [mul_nonneg hJ.le (Nat.cast_nonneg (α := ℝ) n)]
  have hb₂ : b ≤ a := (min_le_right _ _).trans (div_le_self ha.le hden)
  have hc : J * (n : ℝ) * b < a := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (1 + J * (n : ℝ)))).mp
      (min_le_right (1 / 4 : ℝ) (a / (2 * (1 + J * (n : ℝ)))))
    change b * (2 * (1 + J * (n : ℝ))) ≤ a at h
    nlinarith [hb.le, ha]
  obtain ⟨D, hD, hD'⟩ := growth_absorb (n := n) hc (2 * (r + 1) + s * n)
  refine ⟨b, hb, hb₁, hb₂, K * D, by positivity, fun l m => ?_⟩
  exact (hbound b hb.le hb₁ l m).trans
    ((mul_le_mul_of_nonneg_left (hD' m) hK.le).trans_eq (by ring))

private theorem log_sub_mul_le {x y d A : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 ≤ d)
    (h : d * (y - x) ≤ A * x) : (Real.log y - Real.log x) * d ≤ A := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', div_sub_one hx.ne'] at hl
  calc
    _ ≤ ((y - x) / x) * d := mul_le_mul_of_nonneg_right hl hd
    _ = (d * (y - x)) / x := by ring
    _ ≤ _ := (div_le_iff₀ hx).mpr h

private theorem le_exp_mul_of_log_step {x y d A : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : (Real.log y - Real.log x) * d ≤ A) : y ≤ Real.exp (A / d) * x := by
  have h' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((le_div_iff₀ hd).mpr h))
  simpa only [Real.exp_add, Real.exp_log hx, Real.exp_log hy] using h'

private theorem log_step_of_le_exp_mul {x y d A : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hd : 0 < d)
    (h : y ≤ Real.exp (A / d) * x) : |Real.log y - Real.log x| * d ≤ A := by
  have hy := hx.trans_le hxy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy))]
  apply (le_div_iff₀ hd).mp
  have h' := Real.log_le_log hy h
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at h'
  exact sub_le_iff_le_add.mpr h'

private theorem bandFactor_telescopes (r q : ℕ) :
    bandFactor r (q + 1) * ((q : ℝ) - r) = ((q : ℝ) + 1) * bandFactor r q := by
  unfold bandFactor
  rw [Finset.prod_range_succ' (f := fun j => (((q + 1 : ℕ) : ℝ) - j)),
    Finset.prod_range_succ (f := fun j => ((q : ℝ) - j))]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub]
  ring

private theorem bandFactor_log_step {r q : ℕ} (hq : r < q) {d : ℝ}
    (hd : 0 ≤ d) (hdq : d ≤ 1 + (q : ℝ)) :
    (Real.log (bandFactor r (q + 1)) - Real.log (bandFactor r q)) * d ≤
      ((r : ℝ) + 1) * ((r : ℝ) + 2) := by
  have hq₁ : r < q + 1 := by omega
  have hx := zero_lt_one.trans_le (bandFactor_one_le hq)
  have hy := zero_lt_one.trans_le (bandFactor_one_le hq₁)
  apply log_sub_mul_le hx hy hd
  have ht : ((q : ℝ) - r) * (bandFactor r (q + 1) - bandFactor r q) =
      ((r : ℝ) + 1) * bandFactor r q := by
    linear_combination bandFactor_telescopes r q
  have hqr : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hq)
  have hd' : d ≤ ((r : ℝ) + 2) * ((q : ℝ) - r) := hdq.trans (by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (show 0 ≤ (q : ℝ) - r - 1 by linarith)])
  calc
    _ ≤ ((r : ℝ) + 2) * ((q : ℝ) - r) * (bandFactor r (q + 1) - bandFactor r q) :=
      mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr (bandFactor_mono_step r q))
    _ = _ := by rw [mul_assoc, ht]; ring

private theorem guardProd_step {s : ℕ} {b : ℝ} (hb : 0 ≤ b) (l : ℕ)
    (m : Occupation n) (i : Fin n) :
    (∏ j, guard1 s b l (m j)) ≤ ∏ j, guard1 s b l ((m + step i) j) := by
  apply Finset.prod_le_prod₀ (fun j _ => zero_le_one.trans (guard1_ge_one s hb l (m j)))
  intro j _
  by_cases h : j = i
  · subst j
    simpa only [Pi.add_apply, step_self] using guard1_mono s hb l (m i)
  · simp [h]

private theorem guardProd_log_step {s : ℕ} {b : ℝ} (hb : 0 ≤ b) (l : ℕ)
    (m : Occupation n) (i : Fin n) {J : ℝ}
    (h : Real.sqrt (1 + (m i : ℝ)) * (guard1 s b l (m i + 1) - guard1 s b l (m i)) ≤
      J * guard1 s b l (m i)) :
    (Real.log (∏ j, guard1 s b l ((m + step i) j)) - Real.log (∏ j, guard1 s b l (m j))) *
      Real.sqrt (1 + (m i : ℝ)) ≤ J := by
  have he : (∏ j ∈ Finset.univ.erase i, guard1 s b l ((m + step i) j)) =
      ∏ j ∈ Finset.univ.erase i, guard1 s b l (m j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  have hp (k : ℕ) : 0 < guard1 s b l k := zero_lt_one.trans_le (guard1_ge_one s hb l k)
  have hrest : 0 < ∏ j ∈ Finset.univ.erase i, guard1 s b l (m j) :=
    Finset.prod_pos fun j _ => hp (m j)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => guard1 s b l ((m + step i) j))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => guard1 s b l (m j)) (Finset.mem_univ i), he]
  simp only [Pi.add_apply, step_self]
  rw [Real.log_mul (hp (m i + 1)).ne' hrest.ne', Real.log_mul (hp (m i)).ne' hrest.ne',
    add_sub_add_right_eq_sub]
  exact log_sub_mul_le (hp _) (hp _) (Real.sqrt_nonneg _) h

/-- The logarithmic step constant is independent of the guard truncation and damping. -/
theorem guardWeight_logSteps (n r s : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (b : ℝ), 0 ≤ b → b ≤ 1 / 4 →
      ∀ (l : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 → LogSteps (guardWeight (n := n) r s b l γ) L := by
  obtain ⟨K, E, hK, hE, hpoly⟩ := guardValue_poly_growth n r s
  obtain ⟨J, hJ, hratio⟩ := guard1_ratio s
  let T := K * (((r : ℝ) + 2) ^ (2 * (r + 1) + s * n) *
    Real.exp (E * (n : ℝ) * (1 / 4) * Real.sqrt ((r : ℝ) + 2)))
  let A := 2 * (((r : ℝ) + 1) * ((r : ℝ) + 2)) + J
  let L := 1 + A + ((r : ℝ) + 1) * (1 + T)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hT' : 0 ≤ ((r : ℝ) + 1) * (1 + T) := by positivity
  have hL₁ : 1 ≤ L := by dsimp only [L]; linarith
  have hLA : A ≤ L := by dsimp only [L]; linarith
  have hcross : ((r : ℝ) + 1) * (1 + T) ≤ L := by dsimp only [L]; linarith
  refine ⟨L, hL, fun b hb hb' l γ hγ hγ' m i => ?_⟩
  let d := Real.sqrt (1 + (m i : ℝ))
  let D := shiftLevel m
  let Dnext := shiftLevel (m + step i)
  let V := guardValue r s b l m
  let Vnext := guardValue r s b l (m + step i)
  let W := guardWeight r s b l γ m
  let Wnext := guardWeight r s b l γ (m + step i)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdD : d ≤ D := by
    refine (Real.sqrt_le_sqrt (coord_le_shiftLevel m i)).trans ?_
    exact Real.sqrt_le_self_iff.mpr (Or.inr (shiftLevel_one m))
  have hD : 0 < D := shiftLevel_pos m
  have hDn : Dnext = D + 1 := by
    simp only [Dnext, D, shiftLevel, level_add_step, Nat.cast_add, Nat.cast_one, add_assoc]
  have hDnext : 0 < Dnext := shiftLevel_pos (m + step i)
  have hVnext := guardValue_nonneg r s hb l (m + step i)
  have hWV : D ≤ W := shiftLevel_le_guardWeight r s hb hγ l m
  have hW := hD.trans_le hWV
  have hWnext : 0 < Wnext := (shiftLevel_pos (m + step i)).trans_le
    (shiftLevel_le_guardWeight r s hb hγ l (m + step i))
  have hmonoV : V ≤ Vnext := by
    unfold V Vnext guardValue
    rw [level_add_step]
    refine mul_le_mul (pow_le_pow_left₀ ?_ (bandFactor_mono_step r (level m)) _)
      (guardProd_step hb l m i) (Finset.prod_nonneg fun j _ =>
        zero_le_one.trans (guard1_ge_one s hb l (m j))) (sq_nonneg _)
    by_cases hm : level m ≤ r
    · rw [bandFactor_zero hm]
    · exact zero_le_one.trans (bandFactor_one_le (lt_of_not_ge hm))
  have hmonoW : W ≤ Wnext := by
    change D + γ * V ≤ Dnext + γ * Vnext
    exact add_le_add (by rw [hDn]; exact le_add_of_nonneg_right zero_le_one)
      (mul_le_mul_of_nonneg_left hmonoV hγ)
  change |Real.log Wnext - Real.log W| * d ≤ L
  by_cases hm : level m ≤ r
  · have hv : V = 0 := guardValue_zero r s b l m hm
    have hdiff : Wnext - W = 1 + γ * Vnext := by
      change (Dnext + γ * Vnext) - (D + γ * V) = _
      rw [hDn, hv]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hW hmonoW))]
    apply log_sub_mul_le hW hWnext hd.le
    by_cases hmn : level (m + step i) ≤ r
    · rw [hdiff, show Vnext = 0 from guardValue_zero r s b l _ hmn, mul_zero, add_zero, mul_one]
      exact (hdD.trans hWV).trans (le_mul_of_one_le_left hW.le hL₁)
    · have hq : level m = r := by rw [level_add_step] at hmn; omega
      have hq' : shiftLevel (m + step i) = (r : ℝ) + 2 := by
        simp only [shiftLevel, level_add_step, hq, Nat.cast_add, Nat.cast_one]
        ring
      have hv' : Vnext ≤ T := by
        refine (hpoly b hb hb' l (m + step i)).trans ?_
        rw [hq', growth, hq']
        unfold T
        gcongr
      have hdr : d ≤ (r : ℝ) + 1 := hdD.trans (by simp [D, shiftLevel, hq, add_comm])
      rw [hdiff]
      calc
        _ ≤ d * (1 + T) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            ((mul_le_of_le_one_left hVnext hγ').trans hv')) hd.le
        _ ≤ ((r : ℝ) + 1) * (1 + T) := mul_le_mul_of_nonneg_right hdr (by positivity)
        _ ≤ L := hcross
        _ ≤ L * W := le_mul_of_one_le_right hL.le ((shiftLevel_one m).trans hWV)
  · have hm' : r < level m := lt_of_not_ge hm
    have hf : 0 < bandFactor r (level m) := zero_lt_one.trans_le (bandFactor_one_le hm')
    have hf' : 0 < bandFactor r (level (m + step i)) :=
      zero_lt_one.trans_le (bandFactor_one_le (by rw [level_add_step]; omega))
    have hp (u : Occupation n) : 0 < ∏ j, guard1 s b l (u j) :=
      Finset.prod_pos fun j _ => zero_lt_one.trans_le (guard1_ge_one s hb l (u j))
    have hVpos : 0 < V := mul_pos (pow_pos hf _) (hp m)
    have hVnextpos : 0 < Vnext := mul_pos (pow_pos hf' _) (hp _)
    have hband := bandFactor_log_step hm' hd.le hdD
    have hprod := guardProd_log_step hb l m i (hratio b hb hb' l (m i))
    have hlog : (Real.log Vnext - Real.log V) * d ≤ A := by
      unfold Vnext V guardValue A
      rw [Real.log_mul (pow_pos hf' 2).ne' (hp _).ne', Real.log_mul (pow_pos hf 2).ne' (hp m).ne',
        Real.log_pow, Real.log_pow, level_add_step]
      push_cast
      linarith only [hband, hprod]
    have hDlog : (Real.log Dnext - Real.log D) * d ≤ 1 := by
      apply log_sub_mul_le hD hDnext hd.le
      rw [hDn, add_sub_cancel_left, mul_one, one_mul]
      exact hdD
    have hD' := le_exp_mul_of_log_step hD hDnext hd (hDlog.trans hL₁)
    have hV' := le_exp_mul_of_log_step hVpos hVnextpos hd (hlog.trans hLA)
    apply log_step_of_le_exp_mul hW hmonoW hd
    change Dnext + γ * Vnext ≤ Real.exp (L / d) * (D + γ * V)
    calc
      _ ≤ Real.exp (L / d) * D + γ * (Real.exp (L / d) * V) :=
        add_le_add hD' (mul_le_mul_of_nonneg_left hV' hγ)
      _ = _ := by ring

end QG.Oscillator
