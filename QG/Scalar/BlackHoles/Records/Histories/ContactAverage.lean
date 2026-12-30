import QG.ScalarModel.BlackHoles.Contacts

/-! Volume V. The vacuum-input contact law for a uniform internal label. -/

noncomputable section
open scoped Classical BigOperators ComplexConjugate
namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

private theorem dimension_mono_all (d : Mesh) (R : ℝ) : Monotone (D d R) := by
  intro a b hab
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  have hr : 0 ≤ d.rate := d.positive.2.2.2.2.2.1.le
  have hlevels : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hsquares : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg a) hlevels _
  change d.rate * ((a : ℝ) * gap d R)^2 ≤ d.rate * ((b : ℝ) * gap d R)^2
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsquares (sq_nonneg _)) hr

theorem stored_le (d : Mesh) (R : ℝ) (s j r : ℕ) :
    stored d R s j r ≤ s / j := by
  apply Finset.sup_le
  intro n hn
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)

theorem stored_tail (d : Mesh) (R : ℝ) (s j n : ℕ) (hj : 0 < j) :
    ((Finset.range (D d R s)).filter (fun r => n ≤ stored d R s j r)) =
      Finset.range (if n * j ≤ s then D d R (s - n * j) else 0) := by
  ext r
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  by_cases hn : n * j ≤ s
  · rw [ite_eq_left hn]
    constructor
    · rintro ⟨hr, hnr⟩
      let candidates := (Finset.range (s / j + 1)).filter (fun m => r < D d R (s - m * j))
      have h0 : 0 ∈ candidates := by simp [candidates, hr]
      obtain ⟨m, hm, heq⟩ := candidates.exists_mem_eq_sup ⟨0, h0⟩ id
      change stored d R s j r = m at heq
      rw [heq] at hnr
      have hdim := dimension_mono_all d R
        (Nat.sub_le_sub_left (Nat.mul_le_mul_right j hnr) s)
      exact ((Finset.mem_filter.mp hm).2).trans_le hdim
    · intro hr
      refine ⟨hr.trans_le (dimension_mono_all d R (Nat.sub_le _ _)), ?_⟩
      apply Finset.le_sup (f := id)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hj).mpr hn)), hr⟩
  · rw [ite_eq_right hn]
    constructor
    · rintro ⟨_, hnr⟩
      exact (hn ((Nat.le_div_iff_mul_le hj).mp (hnr.trans (stored_le d R s j r)))).elim
    · exact fun h => (Nat.not_lt_zero _ h).elim

theorem card_stored (d : Mesh) (R : ℝ) (s j n : ℕ) (hj : 0 < j) :
    ((Finset.range (D d R s)).filter (fun r => stored d R s j r = n)).card =
      Driven.multiplicity d R s j n := by
  let tail := fun m => (Finset.range (D d R s)).filter (fun r => m ≤ stored d R s j r)
  have hsub : tail (n+1) ⊆ tail n := by
    intro r hr
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hr, Nat.le_of_succ_le hn⟩
  have hfiber :
      ((Finset.range (D d R s)).filter (fun r => stored d R s j r = n)) =
        tail n \ tail (n+1) := by
    ext r
    simp only [tail, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨⟨hr, h.ge⟩, fun hn => by omega⟩
    · rintro ⟨⟨hr, hle⟩, hn⟩
      have hnot : ¬ n+1 ≤ stored d R s j r := fun hh => hn ⟨hr, hh⟩
      exact ⟨hr, by omega⟩
  rw [hfiber, Finset.card_sdiff_of_subset hsub]
  dsimp only [tail]
  rw [stored_tail d R s j n hj, stored_tail d R s j (n+1) hj]
  simp only [Finset.card_range]
  by_cases hn : n * j ≤ s <;> simp [Driven.multiplicity, hn]

theorem passive_vacuum (U : Matrix (Fin 2) (Fin 2) ℂ) {n k : ℕ}
    (hk : k ≤ n) :
    ‖passive U n 0 k‖ ^ 2 = (n.choose k : ℝ) *
      (‖U 1 0‖ ^ 2) ^ k * (‖U 0 0‖ ^ 2) ^ (n-k) := by
  have hsum : (∑ a ∈ Finset.range (k+1), if k-a ≤ 0 then
      (n.choose a : ℂ) * U 1 0 ^ a * U 0 0 ^ (n-a) else 0) =
      (n.choose k : ℂ) * U 1 0 ^ k * U 0 0 ^ (n-k) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro a ha hne
      have hka : ¬ k-a ≤ 0 := by
        have := Finset.mem_range.mp ha
        omega
      simp [hka]
    · simp
  unfold passive
  simp only [Nat.add_zero, min_eq_right hk, Nat.factorial_zero, Nat.cast_one, mul_one]
  have hterm (a : ℕ) :
      (if k-a ≤ 0 then (n.choose a : ℂ)*(Nat.choose 0 (k-a):ℂ)*
            U 1 0^a*U 0 0^(n-a)*U 1 1^(k-a)*U 0 1^(0-(k-a)) else 0) =
      (if k-a ≤ 0 then (n.choose a : ℂ)*U 1 0^a*U 0 0^(n-a) else 0) := by
    split_ifs with ha
    · have : k-a = 0 := by omega
      simp [this]
    · rfl
  simp_rw [hterm]
  rw [hsum]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast]
  have hfac : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcoeff : (Real.sqrt ((↑(n-k).factorial * ↑k.factorial) / ↑n.factorial))^2 *
      (n.choose k : ℝ)^2 = (n.choose k : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hpos)]
    linear_combination (n.choose k : ℝ) * hfac
  calc
    _ = ((Real.sqrt ((↑(n-k).factorial * ↑k.factorial) / ↑n.factorial))^2 *
        (n.choose k : ℝ)^2) * (‖U 1 0‖ ^ 2)^k * (‖U 0 0‖ ^ 2)^(n-k) := by
      simp only [mul_pow, pow_right_comm]
      ring
    _ = _ := by rw [hcoeff]

theorem vacuum_scattering (F : Barrier) (i : QG.ScalarModel.Null.ModeIndex)
    {z : ℝ} (hz : 0 < z) :
    ‖scattering F i z 1 0‖ ^ 2 = Γ F i.type i.degree z ∧
      ‖scattering F i z 0 0‖ ^ 2 = 1 - Γ F i.type i.degree z := by
  change ‖conj (trans F i z)‖ ^ 2 = _ ∧ ‖conj (reflectIn F i z)‖ ^ 2 = _
  rw [Complex.norm_conj, Complex.norm_conj]
  refine ⟨rfl, ?_⟩
  obtain ⟨f, hA, hB⟩ := F.solutions i.type i.degree i.high z hz
  have hflux : ‖F.A i.type i.degree z‖^2 - ‖F.B i.type i.degree z‖^2 = 1 := by
    rw [hA, hB, f.flux]
  have hApos : 0 < ‖F.A i.type i.degree z‖^2 :=
    by linarith [sq_nonneg ‖F.B i.type i.degree z‖]
  simp only [reflectIn, Γ, BH.trans, norm_mul, norm_neg, Complex.norm_conj,
    norm_inv, mul_pow, inv_pow]
  rw [← div_eq_mul_inv, div_eq_iff (ne_of_gt hApos), sub_mul, one_mul,
    inv_mul_cancel₀ (ne_of_gt hApos)]
  linarith

/-- At any level within the schedule, the uniform finite average of the
squared vacuum-input contact amplitudes is the comparison law. The
barrier flux hypothesis applies at positive frequency product, which
holds for every positive level when the radius is nonzero. -/
theorem contactLaw_eq_average {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
    (t : Schedule F d R s₀) (u : t.Port) (hR : R ≠ 0) {s : ℕ} (hs : s ≤ s₀)
    (k : ℕ) :
    contactLaw t u s k =
      (∑ r ∈ Finset.range (D d R s), ‖contact t u s r 0 k‖^2) / D d R s := by
  by_cases hs0 : s = 0
  · subst s
    have hstored (r : ℕ) : stored d R 0 (t.freq u) r = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using stored_le d R 0 (t.freq u) r)
    by_cases hk : k = 0 <;> simp [contactLaw, contact, zeroLevel, exception, hstored, hk]
  by_cases he : exception t u s
  · have hD : D d R s = 1 := he.2.2.2
    by_cases hk : k = 1 <;> simp [contactLaw, contact, hs0, he, not_lt.mpr hs, hD, hk]
  let j := t.freq u
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  let z := massLevel d R s * massLevel d R j
  have hz : 0 < z := by
    have hg : gap d R ≠ 0 := div_ne_zero (ne_of_gt d.positive.2.1) hR
    have hsg : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
    have hjg : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    change 0 < (s * gap d R) * (j * gap d R)
    rw [mul_mul_mul_comm, ← pow_two]
    exact mul_pos (mul_pos hsg hjg) (sq_pos_of_ne_zero hg)
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree z
  let weight := fun n : ℕ => (n.choose k : ℝ) * T^k * (1-T)^(n-k)
  have hpoint (r : ℕ) : ‖contact t u s r 0 k‖^2 = weight (stored d R s j r) := by
    let n := stored d R s j r
    have hcontact : contact t u s r 0 k =
        if k ≤ n then passive (scattering F (t.lineAt u) z) n 0 k else 0 := by
      simp [contact, n, z, j, hs0, he, not_lt.mpr hs]
    rw [hcontact]
    change _ = weight n
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, passive_vacuum _ hk]
      obtain ⟨ht, hr⟩ := vacuum_scattering F (t.lineAt u) hz
      rw [ht, hr]
    · simp [hk, weight, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
  simp_rw [hpoint]
  have hmaps (r : ℕ) (_ : r ∈ Finset.range (D d R s)) :
      stored d R s j r ∈ Finset.range (s/j+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (stored_le d R s j r))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun r => weight (stored d R s j r)),
    Finset.sum_div]
  have hfiber (n : ℕ) :
      (∑ r ∈ (Finset.range (D d R s)).filter (fun r => stored d R s j r = n),
          weight (stored d R s j r)) =
        (Driven.multiplicity d R s j n : ℝ) * weight n := by
    calc
      _ = ∑ _r ∈ (Finset.range (D d R s)).filter (fun r => stored d R s j r = n),
          weight n := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [(Finset.mem_filter.mp hr).2]
      _ = _ := by rw [Finset.sum_const, card_stored d R s j n hj, nsmul_eq_mul]
  simp_rw [hfiber]
  rw [contactLaw, ite_eq_right hs0, ite_eq_right he]
  change (∑ n ∈ Finset.Icc k (s/j),
      (Driven.multiplicity d R s j n : ℝ) / D d R s * n.choose k * T^k * (1-T)^(n-k)) = _
  calc
    _ = ∑ n ∈ Finset.Icc k (s/j),
        (Driven.multiplicity d R s j n : ℝ) * weight n / D d R s := by
      apply Finset.sum_congr rfl
      intro n _
      unfold weight
      ring
    _ = _ := by
      apply Finset.sum_subset
      · intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
      · intro n hn hn'
        have hnk : n < k := by
          have hu := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          exact lt_of_not_ge (fun hl => hn' (Finset.mem_Icc.mpr ⟨hl, hu⟩))
        simp [weight, Nat.choose_eq_zero_of_lt hnk]

end QG.Scalar.Records
