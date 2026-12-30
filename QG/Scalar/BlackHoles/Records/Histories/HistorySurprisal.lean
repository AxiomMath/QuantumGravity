import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration
import QG.Scalar.BlackHoles.Records.Histories.HistoryTrace
import QG.Scalar.BlackHoles.Records.Histories.HistoryEventMarginal

/-! Self-information of the actual numerical prefix law before a floor exit. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Along a positive-weight history the sum of the one-port surprisals
is the negative logarithm of the exact numerical prefix probability. -/
theorem pathLaw_neg_log_eq_contactSurprisal (π : Path t) (m : ℕ)
    (hπ : probability t π ≠ 0) :
    -Real.log (pathLaw t π m) =
      ∑ u : t.Port, if u.val < m then contactSurprisalIncrement t u (prior t π u.val) (π u) else 0 := by
  have hp (u : t.Port) : contactLaw t u (prior t π u.val) (π u).val ≠ 0 := by
    intro h
    apply hπ
    exact Finset.prod_eq_zero (Finset.mem_univ u) h
  rw [pathLaw, Real.log_prod (fun u _ => by
    by_cases hu : u.val < m <;> simp [hu, hp]), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.val < m <;> simp [hu, contactSurprisalIncrement]

/-- On the prefix up through its first exit, centered self-information is
the stopped martingale plus its predictable contact mean. -/
theorem pathLaw_neg_log_eq_stoppedSurprisal (π : Path t) (m floor : ℕ)
    (hπ : probability t π ≠ 0) (habove : ∀ j < m, floor ≤ prior t π j) :
    -Real.log (pathLaw t π m) =
      stoppedContactSum t (contactSurprisalIncrement t) floor π m +
        contactMeanPrefix t (contactSurprisalIncrement t) π m := by
  rw [pathLaw_neg_log_eq_contactSurprisal t π m hπ]
  unfold stoppedContactSum contactMeanPrefix
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.val < m
  · simp only [hu, habove _ hu, and_self, ite_true, contactCentered, sub_add_cancel]
  · simp [hu]

/-- The surprisal of all surviving prefixes, including a possible exit step,
concentrates about the actual predictable entropy sum. -/
theorem pathLaw_surprisal_gaussian_uniform {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      pathEventWeight t (fun π => probability t π ≠ 0 ∧ ∃ m : Fin (horizon+1),
        (∀ j < m.val, floor ≤ prior t π j) ∧
        η * N ≤ |-Real.log (pathLaw t π m.val) -
          contactMeanPrefix t (contactSurprisalIncrement t) π m.val|) ≤
        (horizon+1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4*K)))) := by
  obtain ⟨B, hB, hbound⟩ := contactSurprisalCentered_secondExp_decay_uniform (d := d) hq hc₀ hc
  let r := q / 2
  let C := (d.list.card : ℝ) * (Real.exp (-r * d.δ) / (1 - Real.exp (-r * d.δ)))
  let K := 1 + B * C
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 < d.δ := d.positive.2.1
  have hden : 0 < 1 - Real.exp (-r * d.δ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hr hδ)))
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le hden.le)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro F R s₀ t hR floor horizon hh hd hqfloor N η hround hη hηc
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
  refine le_trans ?_ (stoppedContactSum_max_le_gaussian t hR
    (contactSurprisalIncrement t) floor horizon hh b (fun _ => mul_nonneg hB (Real.exp_pos _).le)
    (by dsimp only [K]; positivity) hη hηc hsum hmoment)
  unfold pathEventWeight
  apply Finset.sum_le_sum
  intro π _
  split_ifs with h h'
  · exact le_rfl
  · obtain ⟨hp, m, hm, hb⟩ := h
    rw [pathLaw_neg_log_eq_stoppedSurprisal t π m.val floor hp hm, add_sub_cancel_right] at hb
    exact (h' ⟨m, hb⟩).elim
  · rw [← pathLaw_full]
    exact pathLaw_nonneg t hR _ _
  · exact le_rfl

theorem pathLaw_surprisal_gaussian (hR : 0 < R) {q c : ℝ}
    (hq : 0 < q) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ {floor horizon : ℕ}, horizon ≤ t.slots * t.rounds →
      1 < D d R floor → q ≤ d.rate * massLevel d R floor / R →
      ∀ {N η : ℝ}, (t.rounds : ℝ) ≤ N → 0 ≤ η → η ≤ 2 * K * c →
      pathEventWeight t (fun π => probability t π ≠ 0 ∧ ∃ m : Fin (horizon+1),
        (∀ j < m.val, floor ≤ prior t π j) ∧
        η * N ≤ |-Real.log (pathLaw t π m.val) -
          contactMeanPrefix t (contactSurprisalIncrement t) π m.val|) ≤
        (horizon+1 : ℝ) * (2 * Real.exp (-(η ^ 2 * N / (4*K)))) := by
  obtain ⟨K, hK, hbound⟩ := pathLaw_surprisal_gaussian_uniform (d := d) hq hc₀ hc
  exact ⟨K, hK, hbound t hR⟩

/-- A fixed-suffix surprisal window has the exact cardinal and maximal
probability bounds used in the two retained-column tests. -/
theorem historySurprisal_window_bounds (hR : 0 < R) (S : Finset (Path t))
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j) {a b : ℝ}
    (hwindow : ∀ π ∈ S, 0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b) :
    (S.card : ℝ) ≤ Real.exp b ∧ ∀ π ∈ S, pathLaw t π m ≤ Real.exp (-a) := by
  have hlaw := history_sum_le_normalized_of_fixed_suffix t S hm τ hS
    (fun π => pathLaw t π m) (fun π => pathLaw_nonneg t hR π m)
    (fun _ _ h => pathLaw_prefix_congr t h)
  rw [pathLaw_sum t hR hm, div_self (by unfold continuationCount; positivity)] at hlaw
  have hmin (π) (hπ : π ∈ S) : Real.exp (-b) ≤ pathLaw t π m := by
    obtain ⟨hp, hw⟩ := hwindow π hπ
    rw [← Real.exp_log hp, Real.exp_le_exp]
    linarith [hw.2]
  constructor
  · have hcount : (S.card : ℝ) * Real.exp (-b) ≤ 1 := by
      refine le_trans ?_ hlaw
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := S) (fun π hπ => hmin π hπ)
    apply (le_div_iff₀ (Real.exp_pos _)).mpr at hcount
    rwa [Real.exp_neg, one_div, inv_inv] at hcount
  · intro π hπ
    obtain ⟨hp, hw⟩ := hwindow π hπ
    rw [← Real.exp_log hp, Real.exp_le_exp]
    linarith [hw.1]

/-- Represent each prefix by the unique full path with the given unused suffix. -/
def fixedSuffixHistories (m : ℕ) (τ : Path t) : Finset (Path t) :=
  Finset.univ.filter fun π => ∀ j : t.Port, m ≤ j.val → π j = τ j

/-- Summing a function of the prefix over one representative per prefix
is exactly the normalized sum over the full path alphabet. -/
theorem fixedSuffixHistories_sum_eq (m : ℕ) (hm : m ≤ t.slots*t.rounds)
    (τ : Path t) (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → f π = f π') :
    (∑ π ∈ fixedSuffixHistories t m τ, f π) = (∑ π : Path t, f π) / continuationCount t m := by
  let tailEquiv : {j : t.Port // m ≤ j.val} ≃ Fin (t.slots * t.rounds - m) :=
    { toFun j := ⟨j.val.val - m, by have := j.val.isLt; have := j.property; omega⟩
      invFun j := ⟨⟨m + j.val, by have := j.isLt; omega⟩, by simp⟩
      left_inv := fun j => Subtype.ext (Fin.ext (by have := j.property; dsimp; omega))
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  let cut := Equiv.piEquivPiSubtypeProd (fun j : t.Port => m ≤ j.val) (fun _ => Fin (s₀ + 1))
  let past (π : Path t) := (cut π).2
  let g (b : {j : t.Port // ¬ m ≤ j.val} → Fin (s₀ + 1)) := f (cut.symm ((cut τ).1, b))
  have hpast (π : Path t) : f π = g (past π) := by
    apply hf
    intro j hj
    simp [past, cut, Nat.not_le.mpr hj]
  have htail {π : Path t} (hπ : π ∈ fixedSuffixHistories t m τ) : (cut π).1 = (cut τ).1 := by
    funext j
    exact (Finset.mem_filter.mp hπ).2 j.val j.property
  have hinj : Set.InjOn past (↑(fixedSuffixHistories t m τ) : Set (Path t)) := by
    intro π hπ π' hπ' h
    exact cut.injective (Prod.ext ((htail hπ).trans (htail hπ').symm) h)
  have hsurj : (fixedSuffixHistories t m τ).image past = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro p
    let π := cut.symm ((cut τ).1, p)
    refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro j hj
      simp [π, cut, hj]
    · simp [π, past]
  have hcard : (Fintype.card ({j : t.Port // m ≤ j.val} → Fin (s₀ + 1)) : ℝ) =
      continuationCount t m := by
    rw [Fintype.card_fun, Fintype.card_congr tailEquiv]
    simp [continuationCount]
  have hfull : (∑ π : Path t, f π) = continuationCount t m * ∑ b, g b := by
    rw [← cut.symm.sum_comp f, Fintype.sum_prod_type]
    have hstep (a : {j : t.Port // m ≤ j.val} → Fin (s₀ + 1))
        (b : {j : t.Port // ¬ m ≤ j.val} → Fin (s₀ + 1)) : f (cut.symm (a, b)) = g b := by
      rw [hpast]
      simp [past]
    simp_rw [hstep]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [hfull, mul_div_cancel_left₀ _ (by unfold continuationCount; positivity), ← hsurj,
    Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun π _ => hpast π

/-- The actual retained numerical prefixes for a given floor and surprisal window. -/
def retainedHistoryPaths (m floor : ℕ) (τ : Path t) (a b : ℝ) : Finset (Path t) :=
  (fixedSuffixHistories t m τ).filter fun π =>
    floor ≤ prior t π m ∧ 0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b

/-- A predicate depending only on the observed prefix has the same full-law
weight as the sum over one representative of each qualifying prefix. -/
theorem historySelection_weight_eq (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (E : Path t → Prop) [DecidablePred E]
    (hE : ∀ π π' : Path t, (∀ j : t.Port, j.val < m → π j = π' j) → (E π ↔ E π')) :
    (∑ π ∈ (fixedSuffixHistories t m τ).filter E, pathLaw t π m) = pathEventWeight t E := by
  rw [Finset.sum_filter, pathEventWeight_eq_prefix t hR hm E hE]
  have hp : ∀ (π π' : Path t), (∀ j : t.Port, j.val < m → π j = π' j) →
      (if E π then pathLaw t π m else 0) = (if E π' then pathLaw t π' m else 0) := by
    intro π π' h
    exact if_congr (hE π π' h) (pathLaw_prefix_congr t h) rfl
  refine (fixedSuffixHistories_sum_eq t m hm τ _ hp).trans ?_
  congr 1
  exact Finset.sum_congr rfl (fun π _ => by by_cases hπ : E π <;> simp only [hπ, ite_true, ite_false])

/-- The constructed selection has exactly the numerical probability of the
corresponding full-path event. -/
theorem retainedHistoryPaths_weight_eq (hR : 0 < R) (m floor : ℕ)
    (hm : m ≤ t.slots*t.rounds) (τ : Path t) (a b : ℝ) :
    (∑ π ∈ retainedHistoryPaths t m floor τ a b, pathLaw t π m) =
      pathEventWeight t (fun π => floor ≤ prior t π m ∧
        0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b) := by
  unfold retainedHistoryPaths
  refine historySelection_weight_eq t hR hm τ (fun π => floor ≤ prior t π m ∧
    0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b) ?_
  intro π π' h
  rw [pathLaw_prefix_congr t h, prior_eq_of_prefix_agrees t h]

/-- The constructed retained set gives the support-size and maximal-weight
budgets with no additional selection hypothesis. -/
theorem retainedHistoryPaths_bounds (hR : 0 < R) (m floor : ℕ)
    (hm : m ≤ t.slots*t.rounds) (τ : Path t) (a b : ℝ) :
    ((retainedHistoryPaths t m floor τ a b).card : ℝ) ≤ Real.exp b ∧
      ∀ π ∈ retainedHistoryPaths t m floor τ a b, pathLaw t π m ≤ Real.exp (-a) := by
  apply historySurprisal_window_bounds t hR _ hm τ
  · exact fun π hπ => (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2
  · exact fun π hπ => (Finset.mem_filter.mp hπ).2.2

/-- For any selection of distinct prefixes above the floor, the discrepancy
between the actual Born mass and the numerical mass is bounded by the
floor-restricted discrepancy on the full path alphabet. -/
theorem historySelection_mass_error (z : Draw t) {m floor : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (S : Finset (Path t))
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (hfloor : ∀ π ∈ S, floor ≤ prior t π m)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    |(∑ π ∈ S, matrixHistoryMass t z π m ρ) - ∑ π ∈ S, pathLaw t π m| ≤
      matrixHistoryDiscrepancy t z ρ m floor := by
  let f (π : Path t) := if floor ≤ prior t π m then
    |matrixHistoryMass t z π m ρ - pathLaw t π m| else 0
  have hf (π : Path t) : 0 ≤ f π := by dsimp only [f]; split <;> positivity
  have hcongr (π π' : Path t) (h : ∀ j : t.Port, j.val < m → π j = π' j) :
      f π = f π' := by
    have hlaw := pathLaw_prefix_congr t h
    have hlev := prior_eq_of_prefix_agrees t h
    have hterm := congrArg (fun M => M.trace.re)
      (selectedHistoryTerm_eq_of_prefix_agrees t z hm h (prior t π m) ρ)
    rw [selectedHistoryTerm_trace_eq,
      show (selectedHistoryTerm t z π' m (prior t π m) ρ).trace.re =
        (selectedHistoryTerm t z π' m (prior t π' m) ρ).trace.re by rw [hlev],
      selectedHistoryTerm_trace_eq] at hterm
    change matrixHistoryMass t z π m ρ = matrixHistoryMass t z π' m ρ at hterm
    simp only [f, hlaw, hlev, hterm]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have heq : (∑ π ∈ S, |matrixHistoryMass t z π m ρ - pathLaw t π m|) = ∑ π ∈ S, f π :=
    Finset.sum_congr rfl fun π hπ => (ite_eq_left (hfloor π hπ)).symm
  rw [heq]
  exact history_sum_le_normalized_of_fixed_suffix t S hm τ hS f hf hcongr

/-- The actual Born mass of the retained set is compared with its full
numerical event weight by the floor-restricted discrepancy. -/
theorem retainedHistoryPaths_mass_error (hR : 0 < R) (z : Draw t) (m floor : ℕ)
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (a b : ℝ)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    |(∑ π ∈ retainedHistoryPaths t m floor τ a b, matrixHistoryMass t z π m ρ) -
      pathEventWeight t (fun π => floor ≤ prior t π m ∧
        0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Icc a b)| ≤
      matrixHistoryDiscrepancy t z ρ m floor := by
  rw [← retainedHistoryPaths_weight_eq t hR m floor hm τ a b]
  exact historySelection_mass_error t z hm τ _
    (fun _ hπ => (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2)
    (fun _ hπ => (Finset.mem_filter.mp hπ).2.1) ρ

end QG.Scalar.Records
