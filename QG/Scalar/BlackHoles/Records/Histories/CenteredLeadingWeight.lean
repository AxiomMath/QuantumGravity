import QG.Scalar.BlackHoles.Records.Histories.HistoryTrace

/-! The centered history recursion's leading weight on a fixed-suffix selection. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private def leadingPrefixProduct (w : t.Port → ℕ → Fin (s₀ + 1) → ℝ) (π : Path t) (m : ℕ) : ℝ :=
  ∏ u : t.Port, if u.val < m then w u (prior t π u.val) (π u) else 1

private theorem leadingPrefixProduct_succ (w : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (π : Path t) (u : t.Port) :
    leadingPrefixProduct t w π (u.val + 1) =
      leadingPrefixProduct t w π u.val * w u (prior t π u.val) (π u) := by
  let a (j : t.Port) := w j (prior t π j.val) (π j)
  have h (j : t.Port) : (if j.val < u.val + 1 then a j else 1) =
      (if j.val < u.val then a j else 1) * (if j = u then a u else 1) := by
    rcases lt_trichotomy j u with h | rfl | h
    · have hj := Fin.lt_def.mp h
      simp [hj, Nat.lt_succ_of_lt hj, h.ne]
    · simp
    · have hj := Fin.lt_def.mp h
      simp [Nat.not_lt.mpr hj.le, Nat.not_lt.mpr hj, h.ne']
  change (∏ j, if j.val < u.val + 1 then a j else 1) =
    (∏ j, if j.val < u.val then a j else 1) * a u
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem leadingPrefixProduct_congr (w : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    {π π' : Path t} {m : ℕ} (h : ∀ j : t.Port, j.val < m → π j = π' j) :
    leadingPrefixProduct t w π m = leadingPrefixProduct t w π' m := by
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · have hp := prior_eq_of_prefix_agrees t (fun i hi => h i (hi.trans hj))
    simp only [ite_eq_left hj, hp, h j hj]
  · simp [hj]

private theorem leadingPrefixProduct_sum_step (w : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (C : ℝ) (hC : ∀ u s, s ≤ s₀ → ∑ k, w u s k = C) (u : t.Port) :
    (s₀ + 1 : ℝ) * (∑ π : Path t, leadingPrefixProduct t w π (u.val + 1)) =
      (∑ π : Path t, leadingPrefixProduct t w π u.val) * C := by
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hshift (k : Fin (s₀ + 1)) (π : Path t) :
      leadingPrefixProduct t w (shift k π) (u.val + 1) =
        leadingPrefixProduct t w π u.val * w u (prior t π u.val) (π u + k) := by
    have hp (j : t.Port) (hj : j.val < u.val) : (shift k π) j = π j := by
      change π j + (Pi.single u k : Path t) j = π j
      rw [Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
    rw [leadingPrefixProduct_succ, leadingPrefixProduct_congr t w hp, prior_eq_of_prefix_agrees t hp]
    change _ * w u _ (π u + (Pi.single u k : Path t) u) = _
    rw [Pi.single_eq_same]
  calc
    _ = ∑ _ : Fin (s₀ + 1), ∑ π : Path t, leadingPrefixProduct t w π (u.val + 1) := by simp
    _ = ∑ k : Fin (s₀ + 1), ∑ π : Path t, leadingPrefixProduct t w (shift k π) (u.val + 1) := by
      exact Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [hshift, ← Finset.mul_sum]
      have hsum := Equiv.sum_comp (Equiv.addLeft (π u)) (fun k => w u (prior t π u.val) k)
      change (∑ k, w u (prior t π u.val) (π u + k)) = _ at hsum
      rw [hsum, hC u (prior t π u.val) (Nat.sub_le _ _)]

private theorem leadingPrefixProduct_sum (w : t.Port → ℕ → Fin (s₀ + 1) → ℝ)
    (C : ℝ) (hC : ∀ u s, s ≤ s₀ → ∑ k, w u s k = C)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ π : Path t, leadingPrefixProduct t w π m) = continuationCount t m * C ^ m := by
  induction m with
  | zero => simp [leadingPrefixProduct, continuationCount, Driven.Path, Driven.Schedule.Port]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    have hc : continuationCount t m = (s₀ + 1 : ℝ) * continuationCount t (m + 1) := by
      have he : t.slots * t.rounds - m = t.slots * t.rounds - (m + 1) + 1 := by omega
      unfold continuationCount
      rw [he, pow_succ, mul_comm]
    apply mul_left_cancel₀ (by positivity : (s₀ + 1 : ℝ) ≠ 0)
    calc
      _ = (∑ π : Path t, leadingPrefixProduct t w π m) * C :=
        leadingPrefixProduct_sum_step t w C hC u
      _ = _ := by rw [ih (Nat.le_of_succ_le hm), hc, pow_succ]; ring

/-- The padded numerical kernel has constant row mass. The normalized total
weight of its depth-`m` prefixes is the row mass to the power `m`. -/
theorem paddedContactPrefix_sum_div (hR : 0 < R) (c : ℝ)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ π : Path t, ∏ u : t.Port, if u.val < m then
        contactLaw t u (prior t π u.val) (π u).val + c else 1) / continuationCount t m =
      (1 + (s₀ + 1 : ℝ) * c) ^ m := by
  have hrow (u : t.Port) (s : ℕ) (hs : s ≤ s₀) :
      (∑ k : Fin (s₀ + 1), (contactLaw t u s k.val + c)) = 1 + (s₀ + 1 : ℝ) * c := by
    rw [Finset.sum_add_distrib, contactLaw_sum t hR u hs]
    simp
  change (∑ π : Path t, leadingPrefixProduct t (fun u s k => contactLaw t u s k.val + c) π m) /
    continuationCount t m = _
  rw [leadingPrefixProduct_sum t _ _ hrow hm]
  exact mul_div_cancel_left₀ _ (by unfold continuationCount; positivity)

/-- On a fixed-suffix selection, the leading centered weight is bounded by the
largest selected numerical prefix probability times the padded row mass to
the power `m`. Monotonicity of the energy allows the same floor in every pad. -/
theorem centeredLeadingWeight_sum_le_of_fixed_suffix (hR : 0 < R) (S : Finset (Path t)) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (floor : ℕ) (hfloor : ∀ π ∈ S, floor ≤ prior t π m)
    (Pmax : ℝ) (hPmax : 0 ≤ Pmax) (hprob : ∀ π ∈ S, pathLaw t π m ≤ Pmax) :
    (∑ π ∈ S, ∏ u : t.Port, if u.val < m then
      let p := contactLaw t u (prior t π u.val) (π u).val
      p * (p + 2 / (D d R (prior t π u.val) : ℝ)) else 1) ≤
        Pmax * (1 + 2 * (s₀ + 1) / (D d R floor : ℝ)) ^ m := by
  let c : ℝ := 2 / (D d R floor : ℝ)
  let w (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) := contactLaw t u s k.val + c
  let w' (u : t.Port) (s : ℕ) (k : Fin (s₀ + 1)) :=
    contactLaw t u s k.val + 2 / (D d R s : ℝ)
  have hfactor_nonneg (π : Path t) (u : t.Port) :
      0 ≤ (if u.val < m then w' u (prior t π u.val) (π u) else 1) := by
    by_cases hu : u.val < m
    · exact ite_eq_left hu ▸ add_nonneg (contactLaw_nonneg t hR u _ _) (by positivity)
    · simp [hu]
  have hw' (π : Path t) : 0 ≤ leadingPrefixProduct t w' π m := by
    exact Finset.prod_nonneg fun u _ => hfactor_nonneg π u
  have hw (π : Path t) : 0 ≤ leadingPrefixProduct t w π m := by
    refine Finset.prod_nonneg fun u _ => ?_
    by_cases hu : u.val < m
    · exact ite_eq_left hu ▸ add_nonneg (contactLaw_nonneg t hR u _ _) (by unfold c; positivity)
    · simp [hu]
  have hcompare (π : Path t) (hπ : π ∈ S) :
      leadingPrefixProduct t w' π m ≤ leadingPrefixProduct t w π m := by
    refine Finset.prod_le_prod₀ (fun u _ => hfactor_nonneg π u) fun u _ => ?_
    by_cases hu : u.val < m
    · have hs := (hfloor π hπ).trans (prior_antitone t π hu.le)
      have hdim : (D d R floor : ℝ) ≤ D d R (prior t π u.val) := by
        exact_mod_cast dimension_mono d hR hs
      have hpos : 0 < (D d R floor : ℝ) := by exact_mod_cast dim_pos d R floor
      have hpad : (2 : ℝ) / D d R (prior t π u.val) ≤ 2 / D d R floor :=
        div_le_div_of_nonneg_left (by norm_num) hpos hdim
      simp only [ite_eq_left hu, w, w', c]
      exact add_le_add le_rfl hpad
    · simp [hu]
  have hfactor (π : Path t) : (∏ u : t.Port, if u.val < m then
      let p := contactLaw t u (prior t π u.val) (π u).val
      p * (p + 2 / (D d R (prior t π u.val) : ℝ)) else 1) =
        pathLaw t π m * leadingPrefixProduct t w' π m := by
    unfold pathLaw leadingPrefixProduct
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u.val < m <;> simp [hu, w']
  have hpad := history_sum_le_normalized_of_fixed_suffix t S hm τ hS
    (fun π => leadingPrefixProduct t w π m) hw
    (fun _ _ h => leadingPrefixProduct_congr t w h)
  calc
    _ ≤ ∑ π ∈ S, Pmax * leadingPrefixProduct t w π m := by
      refine Finset.sum_le_sum fun π hπ => ?_
      rw [hfactor]
      exact mul_le_mul (hprob π hπ) (hcompare π hπ) (hw' π) hPmax
    _ ≤ Pmax * ((∑ π : Path t, leadingPrefixProduct t w π m) / continuationCount t m) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hpad hPmax
    _ = _ := by
      change Pmax * ((∑ π : Path t, ∏ u : t.Port, if u.val < m then
        contactLaw t u (prior t π u.val) (π u).val + c else 1) / continuationCount t m) = _
      rw [paddedContactPrefix_sum_div t hR c hm]
      congr 2
      unfold c
      ring

end QG.Scalar.Records
