import QG.Scalar.BlackHoles.Records.Memory.EntropyBin
import QG.Scalar.BlackHoles.Records.Histories.HistoryScoreBin
import QG.Scalar.BlackHoles.Records.Histories.PathDiscrepancy

/-! Aggregation of the entropy score on a finite partition of retained columns. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem scoreRank_pos_of_trace_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : K.PosSemidef) (hw : 0 < K.trace.re) : 0 < K.rank := by
  rw [hK.isHermitian.rank_eq_card_non_zero_eigs]
  apply Fintype.card_pos_iff.mpr
  by_contra! h
  have he : hK.isHermitian.eigenvalues = 0 := funext fun i =>
    by_contradiction fun hi => h.false ⟨i, hi⟩
  have hz := hK.isHermitian.eigenvalues_eq_zero_iff.mp he
  simp [hz] at hw

/-- Combining the per-bin purity and rank bounds costs the label entropy and
the entropy change under pinching. The weights are the actual trace fractions. -/
theorem entropy_normalizedGram_weighted_score {κ ι : Type} [Fintype κ] [Fintype ι]
    [DecidableEq ι] {n : ℕ} (hn : 0 < n) (label : ι → Fin n)
    (V : Matrix κ ι ℂ) (hw : 0 < (Vᴴ * V).trace.re)
    (x δ : Fin n → ℝ) (D : Fin n → ℕ) (hD : ∀ k, 0 < D k) (hδ : ∀ k, 0 ≤ δ k)
    (B : ℝ) (hB : 0 < B)
    (hprice : ∀ k, let U := gramBinColumn label k V
      ‖Uᴴ * U‖ ^ 2 ≤ B * (Real.exp (-x k) + (D k : ℝ)⁻¹))
    (hrank : ∀ k, let U := gramBinColumn label k V
      (Uᴴ * U).rank ≤ D k ∧ ((Uᴴ * U).rank : ℝ) ≤ Real.exp (x k + δ k)) :
    let W := (Vᴴ * V).trace.re
    let ρ := normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self V) hw
    let p (k : Fin n) := gramBinProbability label k V
    let H := ∑ k, entropyWeight (p k)
    let score := ∑ k, p k * min (x k) (Real.log (D k))
    (score + 2 * Real.log W - Real.log B - Real.log 2 - 2 * H - Real.log n ≤ entropy ρ) ∧
      entropy ρ ≤ score + (∑ k, p k * δ k) + H := by
  intro W ρ p H score
  let U (k : Fin n) := gramBinColumn label k V
  let K (k : Fin n) := (U k)ᴴ * U k
  let w (k : Fin n) := (K k).trace.re
  let σ (k : Fin n) := gramBinState label k V hw
  let mean := ∑ k, p k * entropy (σ k)
  have hW : 0 < W := hw
  have hK (k : Fin n) : (K k).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (U k)
  have hw₀ (k : Fin n) : 0 ≤ w k := (Complex.nonneg_iff.mp (hK k).trace_nonneg).1
  have hp₀ (k : Fin n) : 0 ≤ p k := div_nonneg (hw₀ k) hW.le
  have hmass : ∑ k, w k = W := by
    change ∑ k, (K k).trace.re = (Vᴴ * V).trace.re
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change (∑ k, (gramBinColumn label k V)ᴴ * gramBinColumn label k V).trace.re = _
    rw [gramBinColumn_gram_sum, pinchMatrix_trace]
  have hp₁ : ∑ k, p k = 1 := by
    change (∑ k, w k / W) = 1
    rw [← Finset.sum_div, hmass, div_self hW.ne']
  have hbin := entropy_normalizedGram_binned hn label V hw
  change mean - Real.log n ≤ entropy ρ ∧ entropy ρ ≤ mean + H at hbin
  have hlo : (∑ k, p k * (min (x k) (Real.log (D k)) + 2 * Real.log (w k) -
      Real.log B - Real.log 2)) ≤ mean := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 0 < w k
    · have hσ : σ k = normalizedPSDState (K k) (hK k) hk := dite_eq_left hk
      rw [hσ]
      exact mul_le_mul_of_nonneg_left
        (entropy_normalizedGram_bin_lower (U k) hk (x k) (D k) B
          (Nat.cast_pos.mpr (hD k)) hB (hprice k)) (hp₀ k)
    · have hz : w k = 0 := le_antisymm (le_of_not_gt hk) (hw₀ k)
      have hp : p k = 0 := by change w k / W = 0; rw [hz, zero_div]
      simp [hp]
  have hlog (k : Fin n) : p k * Real.log (w k) =
      -entropyWeight (p k) + p k * Real.log W := by
    by_cases hk : 0 < w k
    · have he : Real.log (p k) = Real.log (w k) - Real.log W :=
        Real.log_div hk.ne' hW.ne'
      rw [entropyWeight, he]
      ring
    · have hz : w k = 0 := le_antisymm (le_of_not_gt hk) (hw₀ k)
      have hp : p k = 0 := by change w k / W = 0; rw [hz, zero_div]
      simp [hp, entropyWeight]
  have hlogsum : (∑ k, p k * Real.log (w k)) = -H + Real.log W := by
    simp only [hlog, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hp₁,
      one_mul, H]
  have he : (∑ k, p k * (min (x k) (Real.log (D k)) + 2 * Real.log (w k) -
      Real.log B - Real.log 2)) = score + 2 * (-H + Real.log W) - Real.log B - Real.log 2 := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hp₁, one_mul, score]
    rw [show (∑ k, p k * (2 * Real.log (w k))) = 2 * ∑ k, p k * Real.log (w k) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring, hlogsum]
    ring
  have hhi : mean ≤ score + ∑ k, p k * δ k := by
    change (∑ k, p k * entropy (σ k)) ≤ _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_add]
    by_cases hk : 0 < w k
    · have hσ : σ k = normalizedPSDState (K k) (hK k) hk := dite_eq_left hk
      have hr : 0 < ((K k).rank : ℝ) := Nat.cast_pos.mpr (scoreRank_pos_of_trace_pos _ (hK k) hk)
      have hrow : Real.log (K k).rank ≤ Real.log (D k) :=
        Real.log_le_log hr (by exact_mod_cast (hrank k).1)
      have hcol : Real.log (K k).rank ≤ x k + δ k :=
        (Real.log_le_iff_le_exp hr).mpr (hrank k).2
      apply mul_le_mul_of_nonneg_left _ (hp₀ k)
      rw [hσ]
      refine (entropy_normalizedPSD_le_log_rank _ (hK k) hk).trans ?_
      by_cases hx : x k ≤ Real.log (D k)
      · rwa [min_eq_left hx]
      · rw [min_eq_right (le_of_not_ge hx)]
        exact hrow.trans (le_add_of_nonneg_right (hδ k))
    · have hz : w k = 0 := le_antisymm (le_of_not_gt hk) (hw₀ k)
      have hp : p k = 0 := by change w k / W = 0; rw [hz, zero_div]
      simp [hp]
  rw [he] at hlo
  exact ⟨by linarith [hbin.1], hbin.2.trans (add_le_add_left hhi H)⟩

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- A common inflation factor works simultaneously for any finite family of
nonnegative purity tests on the same design draw. -/
theorem historyScore_purity_simultaneous {J : Type} [Fintype J]
    (Q : J → Draw t → ℝ) (hQ : ∀ j z, 0 ≤ Q j z) (b : J → ℝ)
    (hb : ∀ j, 0 < b j) (havg : ∀ j, realAverage (Q j) ≤ b j) {Λ : ℝ} (hΛ : 0 < Λ) :
    1 - (Fintype.card J : ℝ) / Λ ≤ probabilityOf (fun z => ∀ j, Q j z ≤ Λ * b j) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  have hfail (j : J) : probabilityOf (fun z => ¬ Q j z ≤ Λ * b j) ≤ Λ⁻¹ := by
    have h := probabilityOf_markov (Q j) (hQ j) (mul_pos hΛ (hb j))
    rw [← realAverage_formula] at h
    refine (probabilityOf_mono (larger := fun z => Λ * b j ≤ Q j z)
      (fun _ hz => le_of_lt (lt_of_not_ge hz))).trans (h.trans ?_)
    calc
      _ ≤ b j / (Λ * b j) := div_le_div_of_nonneg_right (havg j) (mul_nonneg hΛ.le (hb j).le)
      _ = _ := by rw [mul_comm Λ, div_mul_cancel_left₀ (hb j).ne']
  exact probabilityOf_forall_fintype_lower (fun j z => Q j z ≤ Λ * b j) (fun _ => Λ⁻¹)
    hfail (by simp [nsmul_eq_mul, div_eq_mul_inv])

section CoordinateEmbedding

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def scoreCoordMatrix (e : ι ↪ κ) : Matrix κ ι ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

omit [Fintype ι] in
private theorem scoreCoordMatrix_isometry (e : ι ↪ κ) :
    (scoreCoordMatrix e)ᴴ * scoreCoordMatrix e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scoreCoordMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e j)]
  · simp [e.injective.eq_iff, eq_comm]
  · intro x _ hx
    simp [hx]
  · simp

omit [Fintype κ] in
private theorem scoreCoordMatrix_mul_apply {η : Type} (e : ι ↪ κ) (V : Matrix ι η ℂ) (i : ι) (j : η) :
    (scoreCoordMatrix e * V) (e i) j = V i j := by
  simp [Matrix.mul_apply, scoreCoordMatrix, e.injective.eq_iff, Finset.sum_ite_eq]

omit [Fintype κ] in
private theorem scoreCoordMatrix_mul_zero {η : Type} (e : ι ↪ κ) (V : Matrix ι η ℂ)
    (i : κ) (j : η) (h : ¬ ∃ x, e x = i) : (scoreCoordMatrix e * V) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun x _ => by
    simp [scoreCoordMatrix, Ne.symm (fun hx => h ⟨x, hx⟩)]

omit [Fintype κ] in
private theorem mul_scoreCoordMatrix_adjoint_apply {η : Type} (e : ι ↪ κ) (V : Matrix η ι ℂ)
    (i : η) (j : ι) : (V * (scoreCoordMatrix e)ᴴ) i (e j) = V i j := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, scoreCoordMatrix, e.injective.eq_iff,
    Finset.sum_ite_eq]

omit [Fintype κ] in
private theorem mul_scoreCoordMatrix_adjoint_zero {η : Type} (e : ι ↪ κ) (V : Matrix η ι ℂ)
    (i : η) (j : κ) (h : ¬ ∃ x, e x = j) : (V * (scoreCoordMatrix e)ᴴ) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun x _ => by
    simp [Matrix.conjTranspose_apply, scoreCoordMatrix, Ne.symm (fun hx => h ⟨x, hx⟩)]

private theorem scoreCoordMatrix_gram {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    (e : ι ↪ κ) (f : ι' ↪ κ') (V : Matrix ι ι' ℂ) :
    let U := scoreCoordMatrix e * V * (scoreCoordMatrix f)ᴴ
    ‖Uᴴ * U‖ ^ 2 = ‖Vᴴ * V‖ ^ 2 ∧ (Uᴴ * U).rank ≤ V.rank ∧
      (Uᴴ * U).trace = (Vᴴ * V).trace := by
  intro U
  let W := V * (scoreCoordMatrix f)ᴴ
  have hU : U = scoreCoordMatrix e * W := Matrix.mul_assoc _ _ _
  have hUw : Uᴴ * U = Wᴴ * W := by
    rw [hU, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (scoreCoordMatrix e)ᴴ,
      scoreCoordMatrix_isometry, Matrix.one_mul]
  have hW : W * Wᴴ = V * Vᴴ := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (scoreCoordMatrix f)ᴴ, scoreCoordMatrix_isometry, Matrix.one_mul]
  exact ⟨by rw [hUw, rectangular_gram_frobenius_sq W, hW, rectangular_gram_frobenius_sq V],
    (Matrix.rank_mul_le_right Uᴴ U).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)),
    by rw [hUw, Matrix.trace_mul_comm Wᴴ W, hW, Matrix.trace_mul_comm V Vᴴ]⟩

end CoordinateEmbedding

section RetainedPartition

variable {A : Type} [Fintype A] {r s : ℕ}

/-- A positive-end bin is indexed by an old bin, a path bin, and the actual end. -/
abbrev HistoryScoreLabel (r s s₀ : ℕ) := Fin r × Fin s × Fin s₀

/-- The end label encodes the positive level `e` by the index `e - 1`. -/
def historyScorePartitionLabel (S : Finset (Path t)) (m : ℕ)
    (hS : ∀ π ∈ S, 0 < prior t π m) (old : A → Fin r) (path : Path t → Fin s)
    (j : ↥S × A) : HistoryScoreLabel r s s₀ :=
  (old j.2, path j.1.val, ⟨prior t j.1.val m - 1, by
    have h₁ := hS j.1.val j.1.property
    have h₂ : prior t j.1.val m ≤ s₀ := Nat.sub_le _ _
    omega⟩)

/-- The old labels selected by a member of the product partition. -/
def historyScorePartitionOld (old : A → Fin r) (k : HistoryScoreLabel r s s₀) : Finset A :=
  Finset.univ.filter fun a => old a = k.1

/-- The retained histories selected by the path and end labels. -/
def historyScorePartitionPaths (S : Finset (Path t)) (m : ℕ) (path : Path t → Fin s)
    (k : HistoryScoreLabel r s s₀) : Finset (Path t) :=
  S.filter fun π => path π = k.2.1 ∧ prior t π m = k.2.2.val + 1

/-- The fixed-end rectangular column of one bin of the retained partition. -/
def historyScorePartitionColumn (S : Finset (Path t)) (m : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (old : A → Fin r) (path : Path t → Fin s)
    (k : HistoryScoreLabel r s s₀) (z : Draw t) :
    Matrix (Fin (D d R (k.2.2.val + 1)))
      (↥(historyScorePartitionPaths t S m path k) × ↥(historyScorePartitionOld old k)) ℂ :=
  historyScoreBinColumn t z (historyScorePartitionPaths t S m path k) m (k.2.2.val + 1)
    V (historyScorePartitionOld old k) (fun _ _ => True)

private def historyScorePartitionRow (k : HistoryScoreLabel r s s₀) :
    Fin (D d R (k.2.2.val + 1)) ↪ (Σ e : Fin (s₀ + 1), Fin (D d R e.val)) :=
  ⟨fun i => ⟨⟨k.2.2.val + 1, Nat.succ_lt_succ k.2.2.isLt⟩, i⟩,
    fun _ _ h => by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using h⟩

private def historyScorePartitionCol (S : Finset (Path t)) (m : ℕ)
    (old : A → Fin r) (path : Path t → Fin s) (k : HistoryScoreLabel r s s₀) :
    (↥(historyScorePartitionPaths t S m path k) × ↥(historyScorePartitionOld old k)) ↪ (↥S × A) :=
  ⟨fun j => (⟨j.1.val, (Finset.mem_filter.mp j.1.property).1⟩, j.2.val),
    fun _ _ h => Prod.ext (Subtype.ext (congrArg (fun j => j.1.val) h))
      (Subtype.ext (congrArg Prod.snd h))⟩

private theorem historyScorePartitionCol_range (S : Finset (Path t)) (m : ℕ)
    (hS : ∀ π ∈ S, 0 < prior t π m) (old : A → Fin r) (path : Path t → Fin s)
    (k : HistoryScoreLabel r s s₀) (j : ↥S × A) :
    (∃ a, historyScorePartitionCol t S m old path k a = j) ↔
      historyScorePartitionLabel t S m hS old path j = k := by
  constructor
  · rintro ⟨a, rfl⟩
    have h₁ := (Finset.mem_filter.mp a.2.property).2
    have h₂ := (Finset.mem_filter.mp a.1.property).2
    apply Prod.ext h₁
    apply Prod.ext h₂.1
    apply Fin.ext
    change prior t a.1.val m - 1 = _
    omega
  · intro hj
    have h₁ := congrArg Prod.fst hj
    have h₂ := congrArg (fun l => l.2.1) hj
    have h₃ := congrArg (fun l => l.2.2.val) hj
    change prior t j.1.val m - 1 = k.2.2.val at h₃
    have hpos := hS j.1.val j.1.property
    refine ⟨(⟨j.1.val, Finset.mem_filter.mpr ⟨j.1.property, h₂, by omega⟩⟩,
      ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩), rfl⟩

/-- The full-register mask is the fixed-end bin column with its unused rows
and columns padded by zero. It retains the same purity and Born mass. -/
theorem historyScorePartition_purity_rank (z : Draw t) (S : Finset (Path t)) (m : ℕ)
    (hS : ∀ π ∈ S, 0 < prior t π m) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (old : A → Fin r) (path : Path t → Fin s) (k : HistoryScoreLabel r s s₀) :
    let e := Fintype.equivFin (HistoryScoreLabel r s s₀)
    let label := e ∘ historyScorePartitionLabel t S m hS old path
    let U := gramBinColumn label (e k) (selectedHistoryColumn t z S m V)
    let C := historyScorePartitionColumn t S m V old path k z
    ‖Uᴴ * U‖ ^ 2 = ‖Cᴴ * C‖ ^ 2 ∧ (Uᴴ * U).rank ≤ C.rank ∧
      (Uᴴ * U).trace = (Cᴴ * C).trace := by
  intro e label U C
  let E := historyScorePartitionRow (d := d) (R := R) k
  let L := historyScorePartitionCol t S m old path k
  have hU : U = scoreCoordMatrix E * C * (scoreCoordMatrix L)ᴴ := by
    ext i j
    by_cases hj : ∃ x, L x = j
    · obtain ⟨j, rfl⟩ := hj
      rw [mul_scoreCoordMatrix_adjoint_apply]
      have hl : label (L j) = e k := congrArg e
        ((historyScorePartitionCol_range t S m hS old path k (L j)).mp ⟨j, rfl⟩)
      have he := (Finset.mem_filter.mp j.1.property).2.2
      simp only [U, gramBinColumn, Matrix.of_apply, hl, ite_true]
      by_cases hi : ∃ x, E x = i
      · obtain ⟨i, rfl⟩ := hi
        rw [scoreCoordMatrix_mul_apply]
        change (if h : prior t j.1.val m = k.2.2.val + 1 then
          (historyPrefixAtLevel t z j.1.val m h * V) i j.2.val else 0) = C i j
        simp only [C, historyScorePartitionColumn, historyScoreBinColumn, Matrix.of_apply,
          dite_eq_left he, Matrix.mul_apply, historyScoreMaskedAxes, ite_true]
      · rw [scoreCoordMatrix_mul_zero _ _ _ _ hi]
        have hh : prior t j.1.val m ≠ i.1.val := by
          intro h
          apply hi
          obtain ⟨l, a⟩ := i
          have hlv : l = (⟨k.2.2.val + 1, Nat.succ_lt_succ k.2.2.isLt⟩ : Fin (s₀ + 1)) :=
            Fin.ext (h.symm.trans he)
          subst l
          exact ⟨a, rfl⟩
        change (if h : prior t j.1.val m = i.1.val then
          (historyPrefixAtLevel t z j.1.val m h * V) i.2 j.2.val else 0) = 0
        rw [dite_eq_right hh]
    · have hl : label j ≠ e k := by
        intro h
        exact hj ((historyScorePartitionCol_range t S m hS old path k j).mpr (e.injective h))
      rw [mul_scoreCoordMatrix_adjoint_zero _ _ _ _ hj]
      simp [U, gramBinColumn, hl]
  rw [hU]
  exact scoreCoordMatrix_gram E L C

/-- The supplied moment and column-count budgets yield both entropy bounds on
one event of the finite design law. The weights are the Born masses of the
retained bins divided by the total retained mass. -/
theorem historyScorePartition_entropy (S : Finset (Path t)) (m : ℕ)
    (hS : ∀ π ∈ S, 0 < prior t π m) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (old : A → Fin r) (path : Path t → Fin s)
    (hn : 0 < Fintype.card (HistoryScoreLabel r s s₀))
    (x δ : HistoryScoreLabel r s s₀ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 < Λ)
    (hmoment : ∀ k, let C := historyScorePartitionColumn t S m V old path k
      realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) ≤
        B * (Real.exp (-x k) + (D d R (k.2.2.val + 1) : ℝ)⁻¹))
    (hcard : ∀ k, (Fintype.card (↥(historyScorePartitionPaths t S m path k) ×
        ↥(historyScorePartitionOld old k)) : ℝ) ≤ Real.exp (x k + δ k)) :
    let n := Fintype.card (HistoryScoreLabel r s s₀)
    let e := Fintype.equivFin (HistoryScoreLabel r s s₀)
    let label := e ∘ historyScorePartitionLabel t S m hS old path
    1 - (n : ℝ) / Λ ≤ probabilityOf (fun z =>
      let U := selectedHistoryColumn t z S m V
      let W := (Uᴴ * U).trace.re
      let p (k : Fin n) := gramBinProbability label k U
      let H := ∑ k, entropyWeight (p k)
      let score := ∑ k, p k * min (x (e.symm k)) (Real.log (D d R ((e.symm k).2.2.val + 1)))
      ∀ hW : 0 < W,
        let ρ := normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self U) hW
        (score + 2 * Real.log W - Real.log (Λ * B) - Real.log 2 - 2 * H - Real.log n ≤ entropy ρ) ∧
          entropy ρ ≤ score + (∑ k, p k * δ (e.symm k)) + H) := by
  intro n e label
  let cols := historyScorePartitionColumn t S m V old path
  let Q (k : HistoryScoreLabel r s s₀) (z : Draw t) := ‖(cols k z)ᴴ * cols k z‖ ^ 2
  let b (k : HistoryScoreLabel r s s₀) :=
    B * (Real.exp (-x k) + (D d R (k.2.2.val + 1) : ℝ)⁻¹)
  have hb (k : HistoryScoreLabel r s s₀) : 0 < b k := by
    have hd : 0 < (D d R (k.2.2.val + 1) : ℝ) := Nat.cast_pos.mpr (dim_pos _ _ _)
    exact mul_pos hB (add_pos (Real.exp_pos _) (inv_pos.mpr hd))
  refine (historyScore_purity_simultaneous t Q (fun _ _ => sq_nonneg _) b hb hmoment hΛ).trans
    (probabilityOf_mono fun z hz => ?_)
  intro U W p H score hW
  let dim (k : Fin n) := D d R ((e.symm k).2.2.val + 1)
  have hmatch (k : Fin n) := historyScorePartition_purity_rank t z S m hS V old path (e.symm k)
  have hprice (k : Fin n) : let C := gramBinColumn label k U
      ‖Cᴴ * C‖ ^ 2 ≤ (Λ * B) * (Real.exp (-x (e.symm k)) + (dim k : ℝ)⁻¹) := by
    dsimp only
    have h := (hmatch k).1
    change ‖(gramBinColumn label (e (e.symm k)) U)ᴴ * gramBinColumn label (e (e.symm k)) U‖ ^ 2 =
      Q (e.symm k) z at h
    rw [e.apply_symm_apply] at h
    rw [h, mul_assoc]
    exact hz (e.symm k)
  have hrank (k : Fin n) : let C := gramBinColumn label k U
      (Cᴴ * C).rank ≤ dim k ∧ ((Cᴴ * C).rank : ℝ) ≤ Real.exp (x (e.symm k) + δ (e.symm k)) := by
    dsimp only
    have h := (hmatch k).2.1
    change ((gramBinColumn label (e (e.symm k)) U)ᴴ * gramBinColumn label (e (e.symm k)) U).rank ≤
      (cols (e.symm k) z).rank at h
    rw [e.apply_symm_apply] at h
    refine ⟨h.trans ((cols (e.symm k) z).rank_le_card_height.trans_eq (Fintype.card_fin _)), ?_⟩
    have hc := h.trans (cols (e.symm k) z).rank_le_card_width
    exact (Nat.cast_le.mpr hc).trans (hcard (e.symm k))
  exact entropy_normalizedGram_weighted_score hn label U hW (x ∘ e.symm) (δ ∘ e.symm) dim
    (fun _ => dim_pos _ _ _) (fun k => hδ (e.symm k)) (Λ * B) (mul_pos hΛ hB) hprice hrank

end RetainedPartition

end QG.Scalar.Records
