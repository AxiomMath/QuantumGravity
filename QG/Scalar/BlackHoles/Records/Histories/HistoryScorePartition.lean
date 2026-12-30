import QG.Scalar.BlackHoles.Records.Histories.HistoryScoreAggregate

/-! Fixed-width surprisal bins for the finite retained-history entropy score. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

/-- Labels `0, …, n - 1` cover the bounded intervals. The final label
collects the remainder, including probabilities equal to zero. -/
def surprisalGridLabel (width : ℝ) (n : ℕ) (p : ℝ) : Fin (n + 1) :=
  if h : 0 < p ∧ 0 ≤ -Real.log p ∧ ⌊-Real.log p / width⌋₊ < n then
    ⟨⌊-Real.log p / width⌋₊, Nat.lt_succ_of_lt h.2.2⟩
  else Fin.last n

theorem surprisalGridLabel_eq_iff {width : ℝ} (hwidth : 0 < width) {n : ℕ}
    (p : ℝ) (k : Fin (n + 1)) (hk : k.val < n) :
    surprisalGridLabel width n p = k ↔
      0 < p ∧ -Real.log p ∈ Set.Ico ((k.val : ℝ) * width) ((k.val + 1) * width) := by
  let u := -Real.log p
  constructor
  · intro h
    by_cases hreg : 0 < p ∧ 0 ≤ u ∧ ⌊u / width⌋₊ < n
    · have he := congrArg Fin.val h
      simp only [surprisalGridLabel, ← show u = -Real.log p from rfl, dite_eq_left hreg] at he
      rcases (Nat.floor_eq_iff (div_nonneg hreg.2.1 hwidth.le)).mp he with ⟨hl, hu⟩
      exact ⟨hreg.1, (le_div_iff₀ hwidth).mp hl, (div_lt_iff₀ hwidth).mp hu⟩
    · have he := congrArg Fin.val h
      simp only [surprisalGridLabel, ← show u = -Real.log p from rfl, dite_eq_right hreg,
        Fin.val_last] at he
      omega
  · rintro ⟨hp, hL, hU⟩
    have hu : 0 ≤ u := (mul_nonneg (Nat.cast_nonneg _) hwidth.le).trans hL
    have he : ⌊u / width⌋₊ = k.val :=
      (Nat.floor_eq_iff (div_nonneg hu hwidth.le)).mpr
        ⟨(le_div_iff₀ hwidth).mpr hL, (div_lt_iff₀ hwidth).mpr hU⟩
    have hreg : 0 < p ∧ 0 ≤ u ∧ ⌊u / width⌋₊ < n := ⟨hp, hu, he ▸ hk⟩
    apply Fin.ext
    simpa only [surprisalGridLabel, ← show u = -Real.log p from rfl, dite_eq_left hreg] using he

/-- A probability assigned to the overflow label is at most the exponential
cutoff, including the zero-probability case. -/
theorem surprisalGridLabel_overflow_le {width : ℝ} (hwidth : 0 < width) (n : ℕ)
    {p : ℝ} (hp : p ≤ 1) (htail : surprisalGridLabel width n p = Fin.last n) :
    p ≤ Real.exp (-(n : ℝ) * width) := by
  by_cases hpos : 0 < p
  · have hu : 0 ≤ -Real.log p := neg_nonneg.mpr (Real.log_nonpos hpos.le hp)
    have hcut : (n : ℝ) * width ≤ -Real.log p := by
      by_contra! hlt
      have hfloor := (Nat.floor_lt (div_nonneg hu hwidth.le)).mpr ((div_lt_iff₀ hwidth).mpr hlt)
      have hreg : 0 < p ∧ 0 ≤ -Real.log p ∧ ⌊-Real.log p / width⌋₊ < n := ⟨hpos, hu, hfloor⟩
      have he := congrArg Fin.val htail
      simp only [surprisalGridLabel, dite_eq_left hreg, Fin.val_last] at he
      omega
    rw [← Real.exp_log hpos, Real.exp_le_exp]
    linarith
  · exact (le_of_not_gt hpos).trans (Real.exp_pos _).le

/-- The numerical mass of the overflow group is bounded by the number of
available labels times the exponential cutoff. -/
theorem surprisalGrid_overflow_mass {ι : Type} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ j ∈ s, p j ≤ 1) {width : ℝ} (hwidth : 0 < width) (n : ℕ) :
    (∑ j ∈ s.filter (fun j => surprisalGridLabel width n (p j) = Fin.last n), p j) ≤
      (s.card : ℝ) * Real.exp (-(n : ℝ) * width) := by
  let tail := s.filter (fun j => surprisalGridLabel width n (p j) = Fin.last n)
  calc
    (∑ j ∈ tail, p j) ≤ ∑ _j ∈ tail, Real.exp (-(n : ℝ) * width) := by
      apply Finset.sum_le_sum
      intro j hj
      exact surprisalGridLabel_overflow_le hwidth n
        (hp j (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2
    _ = (tail.card : ℝ) * Real.exp (-(n : ℝ) * width) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Real.exp_pos _).le

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- All fixed-suffix representatives with positive end. Surprisal overflow
remains in the partition with a separate label. -/
def historyScoreGridPaths (m : ℕ) (τ : Path t) : Finset (Path t) :=
  (fixedSuffixHistories t m τ).filter (fun π => 0 < prior t π m)

theorem historyScoreGridPaths_end (m : ℕ) (τ : Path t) :
    ∀ π ∈ historyScoreGridPaths t m τ, 0 < prior t π m :=
  fun _ hπ => (Finset.mem_filter.mp hπ).2

private theorem historyScoreGridPaths_suffix (m : ℕ) (τ : Path t) :
    ∀ π ∈ historyScoreGridPaths t m τ, ∀ j : t.Port, m ≤ j.val → π j = τ j :=
  fun _ hπ => (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2

/-- The product labels give a cardinality bound even when some bins are empty. -/
theorem historyScoreGrid_label_count (r s s₀ : ℕ) :
    Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) = (r + 1) * (s + 1) * s₀ := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

theorem historyScoreGrid_label_count_le {r s s₀ u v w : ℕ}
    (hr : r + 1 ≤ u) (hs : s + 1 ≤ v) (he : s₀ ≤ w) :
    Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) ≤ u * v * w := by
  rw [historyScoreGrid_label_count]
  exact Nat.mul_le_mul (Nat.mul_le_mul hr hs) he

variable {A : Type} [Fintype A] {r s : ℕ}

omit [Fintype A] in
private theorem historyScoreGrid_path_bin {width : ℝ} (hwidth : 0 < width)
    (m : ℕ) (τ : Path t) (k : HistoryScoreLabel (r + 1) (s + 1) s₀) (hk : k.2.1.val < s) :
    historyScorePartitionPaths t (historyScoreGridPaths t m τ) m
      (fun π => surprisalGridLabel width s (pathLaw t π m)) k =
        historyScorePathBin t m (k.2.2.val + 1) τ
          ((k.2.1.val : ℝ) * width) ((k.2.1.val + 1) * width) := by
  ext π
  simp only [historyScorePartitionPaths, historyScoreGridPaths, historyScorePathBin,
    Finset.mem_filter, surprisalGridLabel_eq_iff hwidth _ _ hk]
  constructor
  · rintro ⟨⟨hs, _⟩, hw, he⟩
    exact ⟨hs, he, hw⟩
  · rintro ⟨hs, he, hw⟩
    exact ⟨⟨hs, he.symm ▸ Nat.succ_pos _⟩, hw, he⟩

private theorem historyScoreGrid_old_bin {width : ℝ} (hwidth : 0 < width) (p : A → ℝ)
    (k : HistoryScoreLabel (r + 1) (s + 1) s₀) (hk : k.1.val < r) :
    historyScorePartitionOld (fun j => surprisalGridLabel width r (p j)) k =
      historyScoreOldBin p ((k.1.val : ℝ) * width) ((k.1.val + 1) * width) := by
  ext j
  simp only [historyScorePartitionOld, historyScoreOldBin, Finset.mem_filter,
    surprisalGridLabel_eq_iff hwidth _ _ hk]

/-- Whether both coordinates belong to bounded half-open intervals. -/
def historyScoreGridRegular (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : Prop :=
  k.1.val < r ∧ k.2.1.val < s

/-- The sum of the two lower endpoints. Overflow has score zero. -/
def historyScoreGridLower (width : ℝ) (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ :=
  if historyScoreGridRegular k then (k.1.val : ℝ) * width + (k.2.1.val : ℝ) * width else 0

/-- A finite column-count bound even for overflow bins. -/
def historyScoreGridOverflowLoss (A : Type) [Fintype A] : ℝ :=
  Real.log (((Fintype.card (Path t) : ℝ) + 1) * ((Fintype.card A : ℝ) + 1))

theorem historyScoreGridOverflowLoss_nonneg (A : Type) [Fintype A] :
    0 ≤ historyScoreGridOverflowLoss t A := by
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem historyScoreGrid_path_sum_le_one (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (S : Finset (Path t))
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j) :
    ∑ π ∈ S, pathLaw t π m ≤ 1 := by
  have h := history_sum_le_normalized_of_fixed_suffix t S hm τ hS
    (fun π => pathLaw t π m) (fun π => pathLaw_nonneg t hR π m)
    (fun _ _ hpref => pathLaw_prefix_congr t hpref)
  rwa [pathLaw_sum t hR hm, div_self (by unfold continuationCount; positivity)] at h

private theorem historyScoreGrid_moment_factor (a N q : ℝ) (ha : 0 ≤ a) (hN : 0 < N)
    (hq : 0 ≤ q) : a + q / N ≤ (1 + q) * (a + N⁻¹) := by
  rw [mul_add, div_eq_mul_inv]
  exact add_le_add (by nlinarith [mul_nonneg hq ha])
    (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN.le))

/-- The regular groups use the surprisal-bin estimate. In overflow groups the
same uncentered estimate uses only the total old and numerical path masses. -/
theorem historyScoreGrid_moment_rank (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {width : ℝ} (hwidth : 0 < width) (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
    let old := fun j => surprisalGridLabel width r (p j)
    let path := fun π => surprisalGridLabel width s (pathLaw t π m)
    let S := historyScoreGridPaths t m τ
    let C := historyScorePartitionColumn t S m V old path k
    let B := 1 + 4 * (s₀ + 1 : ℝ) * m
    let x := historyScoreGridLower width k
    let loss := if historyScoreGridRegular k then 2 * width else historyScoreGridOverflowLoss t A
    realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) ≤
        B * (Real.exp (-x) + (D d R (k.2.2.val + 1) : ℝ)⁻¹) ∧
      (Fintype.card (↥(historyScorePartitionPaths t S m path k) ×
        ↥(historyScorePartitionOld old k)) : ℝ) ≤ Real.exp (x + loss) := by
  intro old path S C B x loss
  let I := historyScorePartitionOld old k
  let P := historyScorePartitionPaths t S m path k
  have he : 0 < k.2.2.val + 1 := Nat.succ_pos _
  have he₀ : k.2.2.val + 1 ≤ s₀ := Nat.succ_le_of_lt k.2.2.isLt
  have hD : 0 < (D d R (k.2.2.val + 1) : ℝ) := Nat.cast_pos.mpr (dim_pos _ _ _)
  have hbudget (a : ℝ) (ha : 0 ≤ a) :
      a + (s₀ + 1 : ℝ) * (4 / (D d R (k.2.2.val + 1) : ℝ)) * m ≤
        B * (a + (D d R (k.2.2.val + 1) : ℝ)⁻¹) := by
    have h := historyScoreGrid_moment_factor a _ (4 * (s₀ + 1 : ℝ) * m) ha hD (by positivity)
    convert h using 1; ring
  by_cases hk : historyScoreGridRegular k
  · have hI : I = historyScoreOldBin p ((k.1.val : ℝ) * width) ((k.1.val + 1) * width) :=
      historyScoreGrid_old_bin hwidth p k hk.1
    have hP : P = historyScorePathBin t m (k.2.2.val + 1) τ
        ((k.2.1.val : ℝ) * width) ((k.2.1.val + 1) * width) :=
      historyScoreGrid_path_bin t hwidth m τ k hk.2
    have h := historyScoreSurprisalBin_bounds t hR hm he he₀ τ V p hV hp₁
      ((k.1.val : ℝ) * width) ((k.1.val + 1) * width)
      ((k.2.1.val : ℝ) * width) ((k.2.1.val + 1) * width)
    have hx : x = (k.1.val : ℝ) * width + (k.2.1.val : ℝ) * width := by
      simp only [x, historyScoreGridLower, ite_eq_left hk]
    have hl : loss = 2 * width := ite_eq_left hk
    let estimate (P' : Finset (Path t)) (I' : Finset A) : Prop :=
      let C' := fun z => historyScoreBinColumn t z P' m (k.2.2.val + 1) V I' (fun _ _ => True)
      realAverage (fun z => ‖(C' z)ᴴ * C' z‖ ^ 2) ≤
          B * (Real.exp (-x) + (D d R (k.2.2.val + 1) : ℝ)⁻¹) ∧
        (Fintype.card (↥P' × ↥I') : ℝ) ≤ Real.exp (x + loss)
    change estimate P I
    rw [congrArg₂ estimate hP hI]
    dsimp only [estimate]
    rw [hx, hl]
    exact ⟨h.1.trans (hbudget _ (Real.exp_pos _).le), by convert h.2 using 2; ring⟩
  · have hx : x = 0 := ite_eq_right hk
    have hl : loss = historyScoreGridOverflowLoss t A := ite_eq_right hk
    have hp (j : A) : 0 ≤ p j := by
      have h := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg (i := j)
      simpa only [hV, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp h).1
    have hpI : ∑ j ∈ I, p j ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun j _ _ => hp j)).trans_eq hp₁
    have hj (j : A) : p j ≤ 1 :=
      (Finset.single_le_sum (f := p) (fun a _ => hp a) (Finset.mem_univ j)).trans_eq hp₁
    have hP (π : Path t) (hπ : π ∈ P) : π ∈ S := (Finset.mem_filter.mp hπ).1
    have hS := historyScoreGridPaths_suffix t m τ
    have hP₁ : ∑ π ∈ P, pathLaw t π m ≤ 1 :=
      historyScoreGrid_path_sum_le_one t hR hm τ P (fun π hπ => hS π (hP π hπ))
    have hpath₁ (π : Path t) (hπ : π ∈ P) : pathLaw t π m ≤ 1 :=
      (Finset.single_le_sum (f := fun π => pathLaw t π m)
        (fun π _ => pathLaw_nonneg t hR π m) hπ).trans hP₁
    have h := historyScoreBinColumn_secondMoment t hR hm he he₀ τ P
      (fun π hπ => hS π (hP π hπ)) V p hV I (fun _ _ => True) 0 0
      (fun j _ => by simpa only [neg_zero, Real.exp_zero] using hj j)
      (fun π hπ => by simpa only [neg_zero, Real.exp_zero] using hpath₁ π hπ)
    change realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) ≤ _ ∧
      (Fintype.card (↥P × ↥I) : ℝ) ≤ _
    rw [hx, hl, neg_zero, Real.exp_zero, zero_add, historyScoreGridOverflowLoss,
      Real.exp_log (by positivity)]
    constructor
    · have hw₀ : 0 ≤ ∑ j ∈ I, p j := Finset.sum_nonneg fun j _ => hp j
      have hwp : (∑ j ∈ I, p j) * (∑ π ∈ P, pathLaw t π m) ≤ 1 := by
        calc
          _ ≤ 1 * 1 := mul_le_mul hpI hP₁
            (Finset.sum_nonneg fun π _ => pathLaw_nonneg t hR π m) zero_le_one
          _ = 1 := one_mul _
      have hw₂ : (∑ j ∈ I, p j) ^ 2 ≤ 1 := by nlinarith
      refine h.trans (le_trans ?_ (hbudget 1 zero_le_one))
      simp only [add_zero, neg_zero, Real.exp_zero, one_mul]
      apply add_le_add hwp
      gcongr; linarith
    · rw [Fintype.card_prod, Nat.cast_mul]
      exact mul_le_mul
        ((Nat.cast_le.mpr (Fintype.card_subtype_le (· ∈ P))).trans (le_add_of_nonneg_right zero_le_one))
        ((Nat.cast_le.mpr (Fintype.card_subtype_le (· ∈ I))).trans (le_add_of_nonneg_right zero_le_one))
        (Nat.cast_nonneg _) (by positivity)

/-- Clipping the score at the end capacity keeps the interval error at most
two bin widths on a regular group. -/
theorem historyScoreGrid_min_error {width : ℝ} (hwidth : 0 < width)
    (p q L : ℝ) (k : HistoryScoreLabel (r + 1) (s + 1) s₀)
    (hk : historyScoreGridRegular k)
    (hp : surprisalGridLabel width r p = k.1) (hq : surprisalGridLabel width s q = k.2.1) :
    min (historyScoreGridLower width k) L ≤ min (-Real.log p - Real.log q) L ∧
      min (-Real.log p - Real.log q) L ≤ min (historyScoreGridLower width k) L + 2 * width := by
  obtain ⟨_, hpL, hpU⟩ := (surprisalGridLabel_eq_iff hwidth p k.1 hk.1).mp hp
  obtain ⟨_, hqL, hqU⟩ := (surprisalGridLabel_eq_iff hwidth q k.2.1 hk.2).mp hq
  rw [historyScoreGridLower, ite_eq_left hk]
  constructor
  · exact min_le_min (by linarith) le_rfl
  · by_cases hL : (k.1.val : ℝ) * width + (k.2.1.val : ℝ) * width ≤ L
    · rw [min_eq_left hL]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge hL)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))

/-- The bin probability in the entropy formula is the actual Born mass of
that fixed-end group, normalized by the total retained column mass. -/
theorem historyScoreGrid_born_weight (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (width : ℝ)
    (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
    let S := historyScoreGridPaths t m τ
    let old := fun j => surprisalGridLabel width r (p j)
    let path := fun π => surprisalGridLabel width s (pathLaw t π m)
    let U := selectedHistoryColumn t z S m V
    let e := Fintype.equivFin (HistoryScoreLabel (r + 1) (s + 1) s₀)
    let label := e ∘ historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
    let P := historyScorePartitionPaths t S m path k
    let I := historyScorePartitionOld old k
    gramBinProbability label (e k) U =
      (∑ π ∈ P, matrixHistoryMass t z π m (historyScoreBinInput V I (fun _ => True))) /
        (Uᴴ * U).trace.re := by
  intro S old path U e label P I
  have h := (historyScorePartition_purity_rank t z S m (historyScoreGridPaths_end t m τ) V old path k).2.2
  change ((gramBinColumn label (e k) U)ᴴ * gramBinColumn label (e k) U).trace =
    _ at h
  have hend (π : Path t) (hπ : π ∈ P) : prior t π m = k.2.2.val + 1 :=
    (Finset.mem_filter.mp hπ).2.2
  unfold gramBinProbability
  rw [h]
  exact congrArg (· / (Uᴴ * U).trace.re)
    (historyScoreBinColumn_trace t z P hend V I (fun _ _ => True))

/-- The finite weighted score from fixed-width bins, on one design event.
The upper entropy error charges the normalized Born overflow mass explicitly. -/
theorem historyScoreGrid_entropy (hR : 0 < R) (hs₀ : 0 < s₀) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    (r s : ℕ) {width Λ : ℝ} (hwidth : 0 < width) (hΛ : 0 < Λ) :
    let B := 1 + 4 * (s₀ + 1 : ℝ) * m
    let n := Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀)
    let S := historyScoreGridPaths t m τ
    let old := fun j => surprisalGridLabel width r (p j)
    let path := fun π => surprisalGridLabel width s (pathLaw t π m)
    let e := Fintype.equivFin (HistoryScoreLabel (r + 1) (s + 1) s₀)
    let label := e ∘ historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
    1 - (n : ℝ) / Λ ≤ probabilityOf (fun z =>
      let U := selectedHistoryColumn t z S m V
      let W := (Uᴴ * U).trace.re
      let w := fun k => gramBinProbability label k U
      let tail := ∑ k, w k * (if historyScoreGridRegular (e.symm k) then 0 else 1)
      let score := ∑ k, w k * min (historyScoreGridLower width (e.symm k))
        (Real.log (D d R ((e.symm k).2.2.val + 1)))
      ∀ hW : 0 < W,
        let ρ := normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self U) hW
        (score + 2 * Real.log W - Real.log (Λ * B) - Real.log 2 - 3 * Real.log n ≤ entropy ρ) ∧
          entropy ρ ≤ score + 2 * width + tail * historyScoreGridOverflowLoss t A + Real.log n) := by
  intro B n S old path e label
  let δ (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :=
    if historyScoreGridRegular k then 2 * width else historyScoreGridOverflowLoss t A
  have hδ (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : 0 ≤ δ k := by
    dsimp only [δ]
    split_ifs
    · positivity
    · exact historyScoreGridOverflowLoss_nonneg t A
  have hn : 0 < n := by
    change 0 < Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀)
    rw [historyScoreGrid_label_count]
    positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have h := historyScorePartition_entropy t S m (historyScoreGridPaths_end t m τ) V old path
    hn (historyScoreGridLower width) δ hδ B Λ hB hΛ
    (fun k => (historyScoreGrid_moment_rank t hR hm τ V p hV hp₁ hwidth k).1)
    (fun k => (historyScoreGrid_moment_rank t hR hm τ V p hV hp₁ hwidth k).2)
  refine h.trans (probabilityOf_mono fun z hz => ?_)
  intro U W w tail score hW
  obtain ⟨hlo, hhi⟩ := hz hW
  let L := historyScoreGridOverflowLoss t A
  have hw (k : Fin n) : 0 ≤ w k :=
    div_nonneg (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
      (gramBinColumn label k U)).trace_nonneg).1 hW.le
  have hw₁ : ∑ k, w k = 1 := by
    change (∑ k, ((gramBinColumn label k U)ᴴ * gramBinColumn label k U).trace.re / W) = 1
    rw [← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum, gramBinColumn_gram_sum,
      pinchMatrix_trace, div_self hW.ne']
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hH : ∑ k, entropyWeight (w k) ≤ Real.log n := by
    simpa only [Fintype.card_fin] using entropy_le_log_card w hw hw₁
  have htail : (∑ k, w k * δ (e.symm k)) ≤ 2 * width + tail * L := by
    calc
      _ ≤ ∑ k, w k * (2 * width + (if historyScoreGridRegular (e.symm k) then 0 else 1) * L) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k)
        by_cases hk : historyScoreGridRegular (e.symm k)
        · simp only [δ, ite_eq_left hk, zero_mul, add_zero, le_refl]
        · simp only [δ, ite_eq_right hk, one_mul]
          exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hwidth.le)
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
        hw₁, one_mul, tail]
  constructor
  · exact (by linarith only [hH] : _ ≤ _).trans hlo
  · exact hhi.trans (by linarith only [htail, hH])

private theorem grid_average_finset_sum {Ω ι : Type} [Fintype Ω] (s : Finset ι)
    (f : Ω → ι → ℝ) :
    realAverage (fun z => ∑ i ∈ s, f z i) = ∑ i ∈ s, realAverage (fun z => f z i) := by
  simp only [realAverage_formula, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem grid_matrixHistoryMass_average (hR : 0 < R) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hX : X.PosSemidef) :
    realAverage (fun z => matrixHistoryMass t z π m X) = X.trace.re * pathLaw t π m := by
  let a := X.trace.re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp hX.trace_nonneg).1
  have ht : X.trace = (a : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hX.trace_nonneg).2.symm
  by_cases hzero : a = 0
  · have hXzero : X = 0 := hX.trace_eq_zero_iff.mp (by rw [ht, hzero, Complex.ofReal_zero])
    simp [hXzero, matrixHistoryMass, realAverage_formula]
  let ρ := (↑(a⁻¹) : ℂ) • X
  have hρ : ρ.PosSemidef := hX.smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr ha, by simp⟩)
  have htρ : ρ.trace = 1 := by
    simp [ρ, Matrix.trace_smul, ht, Complex.ofReal_ne_zero.mpr hzero]
  have hx : X = (a : ℂ) • ρ := by
    simp [ρ, smul_smul, hzero]
  have hs (z : Draw t) : matrixHistoryMass t z π m X = a * matrixHistoryMass t z π m ρ := by
    conv_lhs => rw [hx]
    simp only [matrixHistoryMass, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change realAverage (fun z => matrixHistoryMass t z π m X) = a * pathLaw t π m
  simp only [hs, realAverage_formula, ← Finset.mul_sum, mul_div_assoc]
  rw [← realAverage_formula, matrixHistoryMass_average t hR π hm ρ hρ htρ]

omit [Fintype A] in
private theorem grid_binInput_trace (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (I : Finset A) :
    (historyScoreBinInput V I (fun _ => True)).trace.re = ∑ j ∈ I, p j := by
  let M := historyScoreMaskedAxes V I (fun _ => True)
  have he (j : ↥I) : (Mᴴ * M) j j = (Vᴴ * V) j.val j.val := by
    simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, historyScoreMaskedAxes,
      Matrix.of_apply, ite_true]
  rw [← historyScoreMaskedAxes_body_gram, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, ← show M = historyScoreMaskedAxes V I (fun _ => True) from rfl,
    Complex.re_sum, he, hV, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  exact Finset.sum_coe_sort I p

/-- The design mean of the actual unnormalized Born bin weight equals the
product of the classical path mass and the old eigenvalue mass. -/
theorem historyScoreGrid_born_mass_average (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (width : ℝ)
    (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
    let S := historyScoreGridPaths t m τ
    let old := fun j => surprisalGridLabel width r (p j)
    let path := fun π => surprisalGridLabel width s (pathLaw t π m)
    let C := historyScorePartitionColumn t S m V old path k
    let P := historyScorePartitionPaths t S m path k
    let I := historyScorePartitionOld old k
    realAverage (fun z => ((C z)ᴴ * C z).trace.re) =
      (∑ j ∈ I, p j) * (∑ π ∈ P, pathLaw t π m) := by
  intro S old path C P I
  let X := historyScoreBinInput V I (fun _ => True)
  have hX : X.PosSemidef := by
    dsimp only [X]
    rw [← historyScoreMaskedAxes_body_gram]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have ht : X.trace.re = ∑ j ∈ I, p j := grid_binInput_trace V p hV I
  have hend (π : Path t) (hπ : π ∈ P) : prior t π m = k.2.2.val + 1 :=
    (Finset.mem_filter.mp hπ).2.2
  have hC (z : Draw t) : ((C z)ᴴ * C z).trace.re = ∑ π ∈ P, matrixHistoryMass t z π m X :=
    historyScoreBinColumn_trace t z P hend V I (fun _ _ => True)
  simp only [hC, grid_average_finset_sum, grid_matrixHistoryMass_average t hR _ hm X hX,
    ht, Finset.mul_sum]

/-- The total unnormalized weight of the retained overflow bins. -/
def historyScoreGridBornOverflow (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (width : ℝ) (r s : ℕ) : ℝ :=
  ∑ k : HistoryScoreLabel (r + 1) (s + 1) s₀,
    if historyScoreGridRegular k then 0 else
      let S := historyScoreGridPaths t m τ
      let old := fun j => surprisalGridLabel width r (p j)
      let path := fun π => surprisalGridLabel width s (pathLaw t π m)
      let C := historyScorePartitionColumn t S m V old path k z
      (Cᴴ * C).trace.re

/-- The normalized overflow in the entropy estimate equals the unnormalized
Born overflow divided by the actual total retained Born mass. -/
theorem historyScoreGrid_born_overflow_fraction (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (width : ℝ) (r s : ℕ) :
    let S := historyScoreGridPaths t m τ
    let old := fun j => surprisalGridLabel width r (p j)
    let path := fun π => surprisalGridLabel width s (pathLaw t π m)
    let U := selectedHistoryColumn t z S m V
    let e := Fintype.equivFin (HistoryScoreLabel (r + 1) (s + 1) s₀)
    let label := e ∘ historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
    (∑ k, gramBinProbability label k U * (if historyScoreGridRegular (e.symm k) then 0 else 1)) =
      historyScoreGridBornOverflow t m τ z V p width r s / (Uᴴ * U).trace.re := by
  intro S old path U e label
  let f (k : Fin (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀))) :=
    gramBinProbability label k U * (if historyScoreGridRegular (e.symm k) then 0 else 1)
  change (∑ k, f k) = _
  rw [← e.sum_comp f, historyScoreGridBornOverflow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f, Equiv.symm_apply_apply]
  by_cases hk : historyScoreGridRegular k
  · simp only [ite_eq_left hk, mul_zero, zero_div]
  · simp only [ite_eq_right hk, mul_one, gramBinProbability]
    exact congrArg (fun x : ℂ => x.re / (Uᴴ * U).trace.re)
      (historyScorePartition_purity_rank t z S m (historyScoreGridPaths_end t m τ) V old path k).2.2

/-- A design-mean bound for the total Born overflow. The product label count
is an upper bound on the number of overflow bins to which the cutoff price is
charged. -/
theorem historyScoreGrid_born_overflow_average_le (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {width : ℝ} (hwidth : 0 < width) (r s : ℕ) :
    realAverage (fun z => historyScoreGridBornOverflow t m τ z V p width r s) ≤
      ((r + 1) * (s + 1) * s₀ : ℕ) *
        ((Fintype.card A : ℝ) * Real.exp (-(r : ℝ) * width) +
          ((historyScoreGridPaths t m τ).card : ℝ) * Real.exp (-(s : ℝ) * width)) := by
  let S := historyScoreGridPaths t m τ
  let old := fun j => surprisalGridLabel width r (p j)
  let path := fun π => surprisalGridLabel width s (pathLaw t π m)
  let C := fun k => historyScorePartitionColumn t S m V old path k
  let oldPrice := (Fintype.card A : ℝ) * Real.exp (-(r : ℝ) * width)
  let pathPrice := (S.card : ℝ) * Real.exp (-(s : ℝ) * width)
  have hp (j : A) : 0 ≤ p j := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg (i := j)
    simpa only [hV, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp h).1
  have hpS (π : Path t) : 0 ≤ pathLaw t π m := pathLaw_nonneg t hR π m
  have hS₁ := historyScoreGrid_path_sum_le_one t hR hm τ S (historyScoreGridPaths_suffix t m τ)
  have hp₀ (j : A) : p j ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ j)).trans_eq hp₁
  have hpath₀ (π : Path t) (hπ : π ∈ S) : pathLaw t π m ≤ 1 :=
    (Finset.single_le_sum (f := fun π => pathLaw t π m) (fun π _ => hpS π) hπ).trans hS₁
  have hOldTail : (∑ j ∈ Finset.univ.filter (fun j => old j = Fin.last r), p j) ≤ oldPrice := by
    simpa only [oldPrice, Finset.card_univ] using
      surprisalGrid_overflow_mass Finset.univ p (fun j _ => hp₀ j) hwidth r
  have hPathTail : (∑ π ∈ S.filter (fun π => path π = Fin.last s), pathLaw t π m) ≤ pathPrice :=
    surprisalGrid_overflow_mass S (fun π => pathLaw t π m) hpath₀ hwidth s
  change realAverage (fun z => ∑ k, if historyScoreGridRegular k then 0 else ((C k z)ᴴ * C k z).trace.re) ≤ _
  rw [grid_average_finset_sum]
  calc
    _ ≤ ∑ _k : HistoryScoreLabel (r + 1) (s + 1) s₀, (oldPrice + pathPrice) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : historyScoreGridRegular k
      · simpa only [ite_eq_left hk, realAverage_formula, Finset.sum_const_zero, zero_div]
          using (show 0 ≤ oldPrice + pathPrice by dsimp only [oldPrice, pathPrice]; positivity)
      simp only [ite_eq_right hk]
      rw [historyScoreGrid_born_mass_average t hR hm τ V p hV width k]
      let P := historyScorePartitionPaths t S m path k
      let I := historyScorePartitionOld old k
      change (∑ j ∈ I, p j) * (∑ π ∈ P, pathLaw t π m) ≤ _
      have hPI : P ⊆ S := fun _ hπ => (Finset.mem_filter.mp hπ).1
      have hI₁ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun j _ _ => hp j)).trans_eq hp₁
      have hP₁ := (Finset.sum_le_sum_of_subset_of_nonneg hPI (fun π _ _ => hpS π)).trans hS₁
      rcases not_and_or.mp hk with hOld | hPath
      · have he : k.1 = Fin.last r := by
          apply Fin.ext
          simp only [Fin.val_last]
          have hh := k.1.isLt
          omega
        have hI : I = Finset.univ.filter (fun j => old j = Fin.last r) := by
          simp only [I, historyScorePartitionOld, he]
        have hcap : ∑ j ∈ I, p j ≤ oldPrice := by
          rw [hI]
          exact hOldTail
        calc
          _ ≤ oldPrice * 1 := mul_le_mul hcap hP₁
            (Finset.sum_nonneg fun π _ => hpS π) (by dsimp only [oldPrice]; positivity)
          _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (by dsimp only [pathPrice]; positivity)
      · have he : k.2.1 = Fin.last s := by
          apply Fin.ext
          simp only [Fin.val_last]
          have hh := k.2.1.isLt
          omega
        have hP : P ⊆ S.filter (fun π => path π = Fin.last s) := by
          intro π hπ
          obtain ⟨hπS, hlabel, _⟩ := Finset.mem_filter.mp hπ
          exact Finset.mem_filter.mpr ⟨hπS, hlabel.trans he⟩
        have hcap := (Finset.sum_le_sum_of_subset_of_nonneg hP
          (fun π _ _ => hpS π)).trans hPathTail
        calc
          _ ≤ 1 * pathPrice := mul_le_mul hI₁ hcap (Finset.sum_nonneg fun π _ => hpS π) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_left (by dsimp only [oldPrice]; positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, historyScoreGrid_label_count]

/-- A finite Markov bound on the same uniform design draw as the entropy
event. Divide the certified raw bound by the retained mass for the entropy
overflow charge. -/
theorem historyScoreGrid_born_overflow_event (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {width η : ℝ} (hwidth : 0 < width) (hη : 0 < η) (r s : ℕ) :
    1 - ((r + 1) * (s + 1) * s₀ : ℕ) *
        ((Fintype.card A : ℝ) * Real.exp (-(r : ℝ) * width) +
          ((historyScoreGridPaths t m τ).card : ℝ) * Real.exp (-(s : ℝ) * width)) / η ≤
      probabilityOf (fun z => historyScoreGridBornOverflow t m τ z V p width r s < η) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let Q := fun z => historyScoreGridBornOverflow t m τ z V p width r s
  have hQ (z : Draw t) : 0 ≤ Q z := by
    refine Finset.sum_nonneg fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
  have h := probabilityOf_markov Q hQ hη
  rw [← realAverage_formula] at h
  have hb := div_le_div_of_nonneg_right
    (historyScoreGrid_born_overflow_average_le t hR hm τ V p hV hp₁ hwidth r s) hη.le
  have hc := probabilityOf_compl (fun z => Q z < η)
  simp only [not_lt] at hc
  linarith [h.trans hb]

end QG.Scalar.Records
