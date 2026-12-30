import QG.Scalar.BlackHoles.Records.Histories.ThermalRound
import QG.Scalar.BlackHoles.Records.Histories.FloorConcentration
import QG.Scalar.BlackHoles.Records.Histories.HistoryDensity

/-! Exact extinction of the canonical drive after entry into dimension one. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The complete slot list contains exactly one scalar monopole at frequency one. -/
theorem bottomSlot_unique (hj : 1 ≤ jMax d R) :
    ∃! i : Fin t.slots, t.line i = monopole ∧ t.j i = 1 := by
  have hmem : (monopole, 1) ∈ (d.list : Set ModeIndex) ×ˢ Set.Icc 1 (jMax d R) :=
    ⟨d.positive.1.1, le_rfl, hj⟩
  obtain ⟨i, -, hi⟩ := t.whole.2.2 hmem
  refine ⟨i, ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩, ?_⟩
  intro j hj
  apply t.whole.2.1 (Set.mem_univ j) (Set.mem_univ i)
  exact (Prod.ext hj.1 hj.2).trans hi.symm

/-- At positive level in the one-dimensional sector the distinguished slot
emits exactly one unit on every history of positive comparison weight. -/
theorem bottomContact_prior_succ (π : Path t) (hπ : Driven.probability t π ≠ 0)
    (u : t.Port) (hline : t.lineAt u = monopole) (hj : t.freq u = 1)
    (hs : 0 < prior t π u.val) (hD : D d R (prior t π u.val) = 1) :
    (π u).val = 1 ∧ prior t π (u.val + 1) = prior t π u.val - 1 := by
  have he : exception t u (prior t π u.val) := ⟨hline, hj, hs, hD⟩
  have hk : (π u).val = 1 := by
    by_contra hn
    apply hπ
    unfold Driven.probability
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by
      simp [contactLaw, hs.ne', he, hn])
  exact ⟨hk, by rw [prior_succ t π u, hk, hj, one_mul]⟩

/-- The path remains in dimension one at every later prefix once it enters. -/
theorem bottomDimension_persistent (hR : 0 < R) (π : Path t) {m n : ℕ}
    (hmn : m ≤ n) (hD : D d R (prior t π m) = 1) :
    D d R (prior t π n) = 1 := by
  have hle := dimension_mono d hR (prior_antitone t π hmn)
  have hp := dim_pos d R (prior t π n)
  omega

/-- At least one unit of positive remaining level is removed per completed
round after entry. The index m may be any prefix by the start of round r. -/
theorem bottomContact_round_bound (hR : 0 < R) (hj : 1 ≤ jMax d R)
    (π : Path t) (hπ : Driven.probability t π ≠ 0) {m r : ℕ}
    (hm : m ≤ t.slots * r) (hD : D d R (prior t π m) = 1) :
    ∀ n : ℕ, r + n ≤ t.rounds →
      prior t π (t.slots * (r + n)) ≤ prior t π m - n := by
  obtain ⟨i, hi, -⟩ := bottomSlot_unique t hj
  intro n
  induction n with
  | zero =>
      intro _
      simpa using prior_antitone t π hm
  | succ n ih =>
      intro hn
      have hr : r + n < t.rounds := by omega
      let u := thermalRoundPort t ⟨r + n, hr⟩ i
      have hu : u.val = i.val + t.slots * (r + n) := rfl
      have hstart : t.slots * r ≤ t.slots * (r + n) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have hbefore : t.slots * (r + n) ≤ u.val := by omega
      have hafter : u.val + 1 ≤ t.slots * (r + (n + 1)) := by
        rw [hu, ← Nat.add_assoc, Nat.mul_succ]
        have hi' := i.isLt
        omega
      have hstep : prior t π (u.val + 1) ≤ prior t π u.val - 1 := by
        by_cases hs : 0 < prior t π u.val
        · have hDu := bottomDimension_persistent t hR π ((hm.trans hstart).trans hbefore) hD
          have hline : t.lineAt u = monopole := by
            simpa only [u, Schedule.lineAt, thermalRoundPort_index] using hi.1
          have hfreq : t.freq u = 1 := by
            simpa only [u, Schedule.freq, thermalRoundPort_index] using hi.2
          exact (bottomContact_prior_succ t π hπ u hline hfreq hs hDu).2.le
        · have hzero : prior t π u.val = 0 := by omega
          simpa only [hzero, Nat.zero_sub] using (prior_antitone t π (Nat.le_succ u.val))
      calc
        _ ≤ prior t π (u.val + 1) := prior_antitone t π hafter
        _ ≤ prior t π u.val - 1 := hstep
        _ ≤ prior t π (t.slots * (r + n)) - 1 :=
          Nat.sub_le_sub_right (prior_antitone t π hbefore) 1
        _ ≤ (prior t π m - n) - 1 := Nat.sub_le_sub_right (ih hr.le) 1
        _ = _ := Nat.sub_sub _ _ _

/-- Once in dimension one, at most the remaining integer level many
completed rounds are required to reach zero. -/
theorem bottomContact_terminal_zero (hR : 0 < R) (hj : 1 ≤ jMax d R)
    (π : Path t) (hπ : Driven.probability t π ≠ 0) {m r : ℕ}
    (hm : m ≤ t.slots * r) (hD : D d R (prior t π m) = 1)
    (hbudget : r + prior t π m ≤ t.rounds) :
    prior t π (t.slots * t.rounds) = 0 := by
  have hz := bottomContact_round_bound t hR hj π hπ hm hD _ hbudget
  rw [Nat.sub_self] at hz
  exact Nat.eq_zero_of_le_zero ((prior_antitone t π
    (Nat.mul_le_mul_left _ hbudget)).trans hz)

/-- Uniform linear bound on any integer level in the one-dimensional sector. -/
theorem bottomDimension_level_uniform (d : Mesh) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ} {s : ℕ}, 0 < R → D d R s = 1 → (s : ℝ) ≤ C * R := by
  have hδ := d.positive.2.1
  have hrate := d.positive.2.2.2.2.2.1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := Real.sqrt (Real.log 2 / d.rate) / d.δ
  refine ⟨C, div_pos (Real.sqrt_pos.2 (div_pos hlog hrate)) hδ, ?_⟩
  intro R s hR hD
  have he : Real.exp (d.rate * ((s : ℝ) * gap d R)^2) < (2 : ℝ) := by
    apply (Nat.floor_lt (Real.exp_nonneg _)).mp
    change D d R s < 2
    omega
  have hlogBound := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).2 he
  have hmass : (s : ℝ) * gap d R ≤ Real.sqrt (Real.log 2 / d.rate) := by
    apply (Real.le_sqrt (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le hR.le)) (div_nonneg hlog.le hrate.le)).mpr
    apply (le_div_iff₀ hrate).mpr
    calc
      ((s : ℝ) * gap d R)^2 * d.rate = d.rate * ((s : ℝ) * gap d R)^2 := mul_comm _ _
      _ ≤ _ := hlogBound.le
  have hmass' : (s : ℝ) * d.δ ≤ Real.sqrt (Real.log 2 / d.rate) * R :=
    (div_le_iff₀ hR).mp (by simpa only [gap, mul_div_assoc] using hmass)
  calc
    _ ≤ (Real.sqrt (Real.log 2 / d.rate) * R) / d.δ := (le_div_iff₀ hδ).mpr hmass'
    _ = C * R := by dsimp only [C]; ring

/-- A number of additional rounds depending only linearly on scale suffices
for every supported history that has entered dimension one by their start. -/
theorem bottomContact_terminal_zero_uniform (d : Mesh) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ}
      (t : Schedule F d R s₀), 0 < R → 1 ≤ jMax d R →
      ∀ (π : Path t), Driven.probability t π ≠ 0 → ∀ {m r : ℕ},
        m ≤ t.slots * r → D d R (prior t π m) = 1 →
        r + ⌈C * R⌉₊ ≤ t.rounds → prior t π (t.slots * t.rounds) = 0 := by
  obtain ⟨C, hC, hlevel⟩ := bottomDimension_level_uniform d
  refine ⟨C, hC, ?_⟩
  intro F R s₀ t hR hj π hπ m r hm hD hbudget
  have hceil : prior t π m ≤ ⌈C * R⌉₊ :=
    by simpa only [Nat.ceil_natCast] using Nat.ceil_mono (hlevel hR hD)
  exact bottomContact_terminal_zero t hR hj π hπ hm hD
    ((Nat.add_le_add_left hceil r).trans hbudget)

/-- The joint event of one-dimensional entry and a nonempty terminal
level has exactly zero numerical weight when the stated rounds are available. -/
theorem bottomContact_classical_terminal_failure (hR : 0 < R) (hj : 1 ≤ jMax d R)
    {m r : ℕ} (hm : m ≤ t.slots * r)
    (hbudget : ∀ π : Path t, D d R (prior t π m) = 1 → r + prior t π m ≤ t.rounds) :
    pathEventWeight t (fun π => D d R (prior t π m) = 1 ∧
      prior t π (t.slots * t.rounds) ≠ 0) = 0 := by
  unfold pathEventWeight
  apply Finset.sum_eq_zero
  intro π _
  by_cases hπ : Driven.probability t π = 0
  · simp [hπ]
  · have hex : ¬ (D d R (prior t π m) = 1 ∧ prior t π (t.slots * t.rounds) ≠ 0) :=
      fun h => h.2 (bottomContact_terminal_zero t hR hj π hπ hm h.1 (hbudget π h.1))
    simp [hex]

private theorem bottomContact_stepVector_eq_zero_of_law_eq_zero (hR : 0 < R)
    (z : Draw t) (u : t.Port) {s k : ℕ} (hs : s ≤ s₀) (v : ℕ → ℂ)
    (h : contactLaw t u s k = 0) :
    stepVector t u z s k v = 0 := by
  rw [contactLaw_eq_average t u hR.ne' hs, div_eq_zero_iff] at h
  have hd : (D d R s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (dim_pos d R s)).ne'
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp (h.resolve_right hd)
  funext b
  by_cases hb : b < D d R s
  · have hsq := hsum b (Finset.mem_range.mpr hb)
    have hzero : contact t u s b 0 k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    simp [stepVector, hb, hzero]
  · simp [stepVector, hb]

private theorem bottomContact_pathVector_eq_zero_of_factor (hR : 0 < R)
    (z : Draw t) (π : Path t) (v : ℕ → ℂ) (u : t.Port)
    (hbad : contactLaw t u (prior t π u.val) (π u).val = 0)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (hu : u.val < m) :
    pathVector t z π m v = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
      let j : t.Port := ⟨m, hm⟩
      change pathVector t z π (j.val + 1) v = 0
      rw [pathVector_succ]
      by_cases he : u.val < m
      · rw [ih (Nat.le_of_succ_le hm) he]
        ext b
        simp [stepVector]
      · have hj : j = u := Fin.ext (by change m = u.val; omega)
        rw [hj]
        exact bottomContact_stepVector_eq_zero_of_law_eq_zero t hR z u
          (Nat.sub_le _ _) _ hbad

/-- A history with zero classical probability has zero canonical amplitude
for every draw and every input density. -/
theorem bottomContact_matrixHistoryMass_eq_zero_of_probability_eq_zero (hR : 0 < R)
    (z : Draw t) (π : Path t) (hπ : Driven.probability t π = 0)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    matrixHistoryMass t z π (t.slots * t.rounds) ρ = 0 := by
  unfold Driven.probability at hπ
  obtain ⟨u, -, hu⟩ := Finset.prod_eq_zero_iff.mp hπ
  have hmargin : prefixMatrix t z π (t.slots * t.rounds) = 0 := by
    ext b a
    change pathVector t z π (t.slots * t.rounds) (fun j => if j = a.val then 1 else 0) b.val = 0
    rw [bottomContact_pathVector_eq_zero_of_factor t hR z π _ u hu le_rfl u.isLt]
    rfl
  simp [matrixHistoryMass, hmargin]

/-- The actual canonical Born law has the same exact extinction on entry,
for every setting and every input matrix. -/
theorem bottomContact_born_terminal_failure (hR : 0 < R) (hj : 1 ≤ jMax d R)
    (z : Draw t) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    {m r : ℕ} (hm : m ≤ t.slots * r)
    (hbudget : ∀ π : Path t, D d R (prior t π m) = 1 → r + prior t π m ≤ t.rounds) :
    (∑ π : Path t, if D d R (prior t π m) = 1 ∧ prior t π (t.slots * t.rounds) ≠ 0
      then matrixHistoryMass t z π (t.slots * t.rounds) ρ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  split_ifs with h
  · apply bottomContact_matrixHistoryMass_eq_zero_of_probability_eq_zero t hR z π _ ρ
    by_contra hp
    exact h.2 (bottomContact_terminal_zero t hR hj π hp hm h.1 (hbudget π h.1))
  · rfl

/-- If every supported history enters dimension one with enough complete
rounds left, the full numerical law and every normalized canonical Born
law assign probability one to terminal emptiness. Entry may depend on the path. -/
theorem bottomContact_terminal_laws (hR : 0 < R) (hj : 1 ≤ jMax d R)
    (hentry : ∀ π : Path t, Driven.probability t π ≠ 0 → ∃ m r : ℕ,
      m ≤ t.slots * r ∧ D d R (prior t π m) = 1 ∧ r + prior t π m ≤ t.rounds) :
    pathEventWeight t (fun π => prior t π (t.slots * t.rounds) = 0) = 1 ∧
    ∀ (z : Draw t) (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ), ρ.trace = 1 →
      (∑ π : Path t, if prior t π (t.slots * t.rounds) = 0 then
        matrixHistoryMass t z π (t.slots * t.rounds) ρ else 0) = 1 := by
  have hsupp (π : Path t) (h : prior t π (t.slots * t.rounds) ≠ 0) :
      Driven.probability t π = 0 := by
    by_contra hp
    obtain ⟨m, r, hm, hd, hb⟩ := hentry π hp
    exact h (bottomContact_terminal_zero t hR hj π hp hm hd hb)
  constructor
  · unfold pathEventWeight
    rw [← path_probability_sum t hR]
    apply Finset.sum_congr rfl
    intro π _
    split_ifs with h
    · rfl
    · exact (hsupp π h).symm
  · intro z ρ htrace
    calc
      _ = ∑ π : Path t, matrixHistoryMass t z π (t.slots * t.rounds) ρ := by
        apply Finset.sum_congr rfl
        intro π _
        split_ifs with h
        · rfl
        · exact (bottomContact_matrixHistoryMass_eq_zero_of_probability_eq_zero
            t hR z π (hsupp π h) ρ).symm
      _ = 1 := by
        rw [matrixHistoryMass_sum t hR z ρ htrace le_rfl]
        simp [continuationCount]

end QG.Scalar.Records
