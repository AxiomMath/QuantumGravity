import QG.Scalar.BlackHoles.Records.Histories.HistoryScorePartition
import QG.Scalar.BlackHoles.Records.Histories.ThermalWindowProbability
import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakGuard

/-! Entropy on the finite Born partition and the numerical thermal score. -/

noncomputable section
open Filter
open scoped Classical ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type} [Fintype A]

private theorem peakOldWeight_nonneg (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (j : A) : 0 ≤ p j := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg (i := j)
  simpa only [hV, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp h).1

omit [Fintype A] in
private theorem peakOldBin_posSemidef (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A) :
    (historyScoreBinInput V I (fun _ => True)).PosSemidef := by
  rw [← historyScoreMaskedAxes_body_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

omit [Fintype A] in
private theorem peakOldBin_trace (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (I : Finset A) :
    (historyScoreBinInput V I (fun _ => True)).trace = ((∑ j ∈ I, p j : ℝ) : ℂ) := by
  let U := historyScoreMaskedAxes V I (fun _ => True)
  have h (j : ↥I) : (Uᴴ * U) j j = (Vᴴ * V) j.val j.val := by
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, historyScoreMaskedAxes,
      Matrix.of_apply, ite_true]
  rw [← historyScoreMaskedAxes_body_gram, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, ← show U = historyScoreMaskedAxes V I _ from rfl,
    h, hV, Matrix.diagonal_apply_eq, Complex.ofReal_sum]
  exact Finset.sum_coe_sort I (fun j => (p j : ℂ))

private def peakOldBinDensity (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (I : Finset A) :
    Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ :=
  let w := ∑ j ∈ I, p j
  if 0 < w then (w⁻¹ : ℝ) • historyScoreBinInput V I (fun _ => True)
  else historyScoreBinInput V Finset.univ (fun _ => True)

private theorem peakOldBinDensity_spec (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    (I : Finset A) :
    (peakOldBinDensity V p I).PosSemidef ∧ (peakOldBinDensity V p I).trace = 1 := by
  dsimp only [peakOldBinDensity]
  split_ifs with h
  · refine ⟨(peakOldBin_posSemidef V I).smul (inv_nonneg.mpr h.le), ?_⟩
    rw [Matrix.trace_smul, peakOldBin_trace V p hV, Complex.real_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')]
  · exact ⟨peakOldBin_posSemidef V _, by rw [peakOldBin_trace V p hV, hp₁, Complex.ofReal_one]⟩

omit [Fintype A] in
private theorem peakOldBinDensity_zero (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (I : Finset A)
    (h : ∑ j ∈ I, p j = 0) :
    historyScoreBinInput V I (fun _ => True) = 0 :=
  (peakOldBin_posSemidef V I).trace_eq_zero_iff.mp (by rw [peakOldBin_trace V p hV I, h]; norm_num)

private def peakGridOld (p : A → ℝ) (r : ℕ) (width : ℝ) (i : Fin (r + 1)) : Finset A :=
  Finset.univ.filter fun j => surprisalGridLabel width r (p j) = i

/-- The normalized retained receiver state uses the actual Born column
trace at this cut. -/
def thermalPeakRetainedEntropy (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ)
    (hW : let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
      0 < (Uᴴ * U).trace.re) : ℝ :=
  let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
  entropy (normalizedPSDState _ (Matrix.posSemidef_conjTranspose_mul_self U) hW)

/-- The numerical sum uses the unchanged old-column weights, the actual
prefix law, and the end dimension of that same prefix. -/
def thermalPeakNumericalEntropy (m : ℕ) (p : A → ℝ) : ℝ :=
  ∑ j, p j * ∑ π : Path t, probability t π *
    min (-Real.log (p j) - Real.log (pathLaw t π m)) (Real.log (D d R (prior t π m) : ℝ))

private def peakEntropyBinBorn (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (width : ℝ)
    {r s : ℕ} (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ :=
  let C := historyScorePartitionColumn t (historyScoreGridPaths t m τ) m V
    (fun j => surprisalGridLabel width r (p j))
    (fun π => surprisalGridLabel width s (pathLaw t π m)) k z
  (Cᴴ * C).trace.re

private def peakEntropyBinNumerical (m : ℕ) (τ : Path t)
    (p : A → ℝ) (width : ℝ) {r s : ℕ} (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ :=
  (∑ j ∈ peakGridOld p r width k.1, p j) *
    ∑ π ∈ historyScorePartitionPaths t (historyScoreGridPaths t m τ) m
      (fun π => surprisalGridLabel width s (pathLaw t π m)) k, pathLaw t π m

private theorem peakEntropyBin_error {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (τ : Path t) (z : Draw t) (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (width : ℝ)
    {r s : ℕ} (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
    let I := peakGridOld p r width k.1
    |peakEntropyBinBorn t m τ z V p width k - peakEntropyBinNumerical t m τ p width k| ≤
      (∑ j ∈ I, p j) * matrixHistoryDiscrepancy t z (peakOldBinDensity V p I) m 0 := by
  intro I
  let P := historyScorePartitionPaths t (historyScoreGridPaths t m τ) m
    (fun π => surprisalGridLabel width s (pathLaw t π m)) k
  let w := ∑ j ∈ I, p j
  have hP (π : Path t) (hπ : π ∈ P) : ∀ u : t.Port, m ≤ u.val → π u = τ u := by
    have h₁ := (Finset.mem_filter.mp hπ).1
    have h₂ := (Finset.mem_filter.mp h₁).1
    exact (Finset.mem_filter.mp h₂).2
  have he (π : Path t) (hπ : π ∈ P) : prior t π m = k.2.2.val + 1 :=
    (Finset.mem_filter.mp hπ).2.2
  by_cases hw : 0 < w
  · have h := (historyScoreBinColumn_weight_error t z hm τ P hP he V p hV I hw).2.2
    change |peakEntropyBinBorn t m τ z V p width k - peakEntropyBinNumerical t m τ p width k| ≤
      w * matrixHistoryDiscrepancy t z _ m (k.2.2.val + 1) at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    rw [show peakOldBinDensity V p I = (w⁻¹ : ℝ) • historyScoreBinInput V I (fun _ => True) by
      dsimp only [peakOldBinDensity]; exact ite_eq_left hw]
    unfold matrixHistoryDiscrepancy
    apply div_le_div_of_nonneg_right _ (by unfold continuationCount; positivity)
    simp only [Nat.zero_le, ite_true]
    refine Finset.sum_le_sum fun π _ => ?_
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  · have hz : w = 0 := le_antisymm (le_of_not_gt hw)
      (Finset.sum_nonneg fun j _ => peakOldWeight_nonneg V p hV j)
    have h := historyScoreBinColumn_trace t z P he V I (fun _ _ => True)
    dsimp only at h
    change |((historyScoreBinColumn t z P m (k.2.2.val + 1) V I fun _ _ => True)ᴴ *
      historyScoreBinColumn t z P m (k.2.2.val + 1) V I (fun _ _ => True)).trace.re -
        w * ∑ π ∈ P, pathLaw t π m| ≤ w * _
    rw [h, peakOldBinDensity_zero V p hV I hz, hz]
    simp [matrixHistoryMass]

private theorem peakBinBorn_total (m : ℕ) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ) (width : ℝ) (r s : ℕ) :
    (∑ k : HistoryScoreLabel (r + 1) (s + 1) s₀, peakEntropyBinBorn t m τ z V p width k) =
      let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
      (Uᴴ * U).trace.re := by
  let S := historyScoreGridPaths t m τ
  let old j := surprisalGridLabel width r (p j)
  let path π := surprisalGridLabel width s (pathLaw t π m)
  let e := Fintype.equivFin (HistoryScoreLabel (r + 1) (s + 1) s₀)
  let label := e ∘ historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
  let U := selectedHistoryColumn t z S m V
  let f k := ((gramBinColumn label k U)ᴴ * gramBinColumn label k U).trace.re
  have he (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
      peakEntropyBinBorn t m τ z V p width k = f (e k) :=
    congrArg Complex.re
      (historyScorePartition_purity_rank t z S m (historyScoreGridPaths_end t m τ) V old path k).2.2.symm
  simp_rw [he]
  rw [e.sum_comp f]
  change ∑ k, ((gramBinColumn label k U)ᴴ * gramBinColumn label k U).trace.re = _
  rw [← Complex.re_sum, ← Matrix.trace_sum, gramBinColumn_gram_sum, pinchMatrix_trace]


private theorem peakNumericalBin_sum (m : ℕ) (τ : Path t) (p : A → ℝ) (width : ℝ)
    {r s : ℕ} (f : HistoryScoreLabel (r + 1) (s + 1) s₀ → ℝ) :
    (∑ k, peakEntropyBinNumerical t m τ p width k * f k) =
      let S := historyScoreGridPaths t m τ
      let label := historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ)
        (fun j => surprisalGridLabel width r (p j))
        (fun π => surprisalGridLabel width s (pathLaw t π m))
      ∑ q : ↥S × A, p q.2 * pathLaw t q.1.val m * f (label q) := by
  let S := historyScoreGridPaths t m τ
  let old j := surprisalGridLabel width r (p j)
  let path π := surprisalGridLabel width s (pathLaw t π m)
  let label := historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
  let w (q : ↥S × A) := p q.2 * pathLaw t q.1.val m
  have hlabel (π : ↥S) (j : A) (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
      label (π, j) = k ↔ old j = k.1 ∧ path π.val = k.2.1 ∧ prior t π.val m = k.2.2.val + 1 := by
    have hπ := historyScoreGridPaths_end t m τ π.val π.property
    constructor
    · intro he
      have hend := congrArg (fun z : HistoryScoreLabel (r + 1) (s + 1) s₀ => z.2.2.val) he
      change prior t π.val m - 1 = k.2.2.val at hend
      exact ⟨congrArg Prod.fst he, congrArg (fun z => z.2.1) he, by omega⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact Prod.ext h₁ (Prod.ext h₂ (Fin.ext (by change prior t π.val m - 1 = k.2.2.val; omega)))
  have hsum (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
      (∑ q, if label q = k then w q else 0) = peakEntropyBinNumerical t m τ p width k := by
    rw [Fintype.sum_prod_type]
    let a := ∑ j ∈ peakGridOld p r width k.1, p j
    calc
      _ = ∑ π : ↥S,
          if path π.val = k.2.1 ∧ prior t π.val m = k.2.2.val + 1
          then a * pathLaw t π.val m else 0 := by
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [hlabel, w]
        split_ifs with hπ
        · simp only [hπ, and_true]
          dsimp only [a]
          rw [Finset.sum_mul, peakGridOld, Finset.sum_filter]
        · simp [hπ]
      _ = _ := by
        rw [Finset.sum_coe_sort S (fun π => if path π = k.2.1 ∧
          prior t π m = k.2.2.val + 1 then a * pathLaw t π m else 0)]
        rw [peakEntropyBinNumerical, ← Finset.sum_filter, Finset.mul_sum]
        rfl
  change _ = ∑ q, w q * f (label q)
  simp_rw [← hsum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private def peakPrefixRepresentative (m : ℕ) (τ π : Path t) : Path t :=
  fun u => if u.val < m then π u else τ u

private theorem peakPrefixMean_eq (hR : 0 < R) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (τ : Path t) (f : Path t → ℝ)
    (hf : ∀ π ρ, (∀ u : t.Port, u.val < m → π u = ρ u) → f π = f ρ) :
    (∑ π ∈ fixedSuffixHistories t m τ, pathLaw t π m * f π) =
      ∑ π : Path t, probability t π * f π := by
  let P := fixedSuffixHistories t m τ
  let rep := peakPrefixRepresentative t m τ
  have hrep (ρ : Path t) : rep ρ ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
    exact ite_eq_right (Nat.not_lt.mpr hu)
  have hag (ρ π : Path t) (hπ : π ∈ P) :
      (∀ u : t.Port, u.val < m → ρ u = π u) ↔ rep ρ = π := by
    constructor
    · intro h
      funext u
      by_cases hu : u.val < m
      · exact (ite_eq_left hu).trans (h u hu)
      · exact (ite_eq_right hu).trans ((Finset.mem_filter.mp hπ).2 u (Nat.le_of_not_gt hu)).symm
    · intro h u hu
      simpa only [rep, peakPrefixRepresentative, ite_eq_left hu] using congrFun h u
  calc
    _ = ∑ π ∈ P, (∑ ρ : Path t, if rep ρ = π then probability t ρ else 0) * f π := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [← suffix_prefix_event_eq_pathLaw t hR π hm, pathEventWeight]
      simp_rw [hag _ π hπ]
    _ = ∑ ρ : Path t, probability t ρ * f ρ := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (hrep ρ), hf (rep ρ) ρ]
      exact fun u hu => ite_eq_left hu

private theorem peakPathLaw_le_one (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (π : Path t) : pathLaw t π m ≤ 1 := by
  rw [← suffix_prefix_event_eq_pathLaw t hR π hm]
  simpa only [pathEventWeight, ite_true, path_probability_sum t hR] using
    (pathEventWeight_mono t hR (G := fun _ => True) fun _ _ _ => trivial)

private theorem peakNumericalEntropy_fixedSuffix (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (p : A → ℝ) (hp : ∀ j, 0 ≤ p j) (hp₁ : ∀ j, p j ≤ 1) :
    thermalPeakNumericalEntropy t m p =
      ∑ q : ↥(historyScoreGridPaths t m τ) × A, p q.2 * pathLaw t q.1.val m *
        min (-Real.log (p q.2) - Real.log (pathLaw t q.1.val m))
          (Real.log (D d R (prior t q.1.val m) : ℝ)) := by
  let L (π : Path t) := Real.log (D d R (prior t π m) : ℝ)
  let f (j : A) (π : Path t) := min (-Real.log (p j) - Real.log (pathLaw t π m)) (L π)
  have hf (j : A) (π ρ : Path t)
      (h : ∀ u : t.Port, u.val < m → π u = ρ u) : f j π = f j ρ := by
    simp only [f, L, pathLaw_prefix_congr t h, prior_eq_of_prefix_agrees t h]
  change (∑ j, p j * ∑ π, probability t π * f j π) = _
  simp_rw [← peakPrefixMean_eq t hR hm τ _ (hf _), Finset.mul_sum]
  rw [Finset.sum_comm]
  let g (π : Path t) := ∑ j, p j * (pathLaw t π m * f j π)
  have hg (π : Path t) (hπ : ¬ 0 < prior t π m) : g π = 0 := by
    have hzero : prior t π m = 0 := Nat.eq_zero_of_not_pos hπ
    have hL : L π = 0 := by simp [L, hzero, D, dim]
    unfold g
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : 0 ≤ -Real.log (p j) - Real.log (pathLaw t π m) := by
      have hl₁ := Real.log_nonpos (hp j) (hp₁ j)
      have hl₂ := Real.log_nonpos (pathLaw_nonneg t hR π m) (peakPathLaw_le_one t hR hm π)
      linarith
    simp [f, hL, min_eq_right h]
  change (∑ π ∈ fixedSuffixHistories t m τ, g π) = _
  rw [← Finset.sum_filter_add_sum_filter_not (fixedSuffixHistories t m τ)
    (fun π => 0 < prior t π m) g]
  rw [show (∑ π ∈ (fixedSuffixHistories t m τ).filter (fun π => ¬ 0 < prior t π m), g π) = 0
    from Finset.sum_eq_zero fun π hπ => hg π (Finset.mem_filter.mp hπ).2, add_zero]
  change ∑ π ∈ historyScoreGridPaths t m τ, g π = _
  rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (historyScoreGridPaths t m τ) g]
  simp only [g, f, L, mul_assoc]


private theorem peakNumericalBin_total (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (p : A → ℝ) (hp₁ : ∑ j, p j = 1)
    (width : ℝ) (r s : ℕ) :
    (∑ k : HistoryScoreLabel (r + 1) (s + 1) s₀, peakEntropyBinNumerical t m τ p width k) =
      pathEventWeight t (fun π => 0 < prior t π m) := by
  have h := peakNumericalBin_sum t m τ p width
    (fun _ : HistoryScoreLabel (r + 1) (s + 1) s₀ => 1)
  simp only [mul_one] at h
  rw [h, Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, hp₁, one_mul]
  rw [Finset.sum_coe_sort (historyScoreGridPaths t m τ) (fun π => pathLaw t π m), historyScoreGridPaths]
  exact historySelection_weight_eq t hR hm τ _ fun _ _ h => by rw [prior_eq_of_prefix_agrees t h]

private theorem peakPositiveEnd_complement (hR : 0 < R) (m : ℕ) :
    pathEventWeight t (fun π => 0 < prior t π m) +
      pathEventWeight t (fun π => prior t π m = 0) = 1 := by
  rw [← path_probability_sum t hR]
  unfold pathEventWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : prior t π m = 0
  · simp [h]
  · simp only [ite_eq_right h, add_zero, ite_eq_left (Nat.pos_of_ne_zero h)]

private def peakBinScore (width : ℝ) {r s : ℕ} (k : HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ :=
  min (historyScoreGridLower width k) (Real.log (D d R (k.2.2.val + 1) : ℝ))

private theorem peakBinScore_bounds (hR : 0 < R) {width : ℝ} (hw : 0 ≤ width)
    {r s : ℕ} (k : HistoryScoreLabel (r + 1) (s + 1) s₀) :
    0 ≤ peakBinScore (d := d) (R := R) width k ∧
      peakBinScore (d := d) (R := R) width k ≤ Real.log (D d R s₀ : ℝ) := by
  have hlog : 0 ≤ Real.log (D d R (k.2.2.val + 1) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (dim_pos _ _ _))
  unfold peakBinScore
  exact ⟨le_min (by unfold historyScoreGridLower; split_ifs <;> positivity) hlog,
    (min_le_right _ _).trans (Real.log_le_log (Nat.cast_pos.mpr (dim_pos _ _ _))
      (Nat.cast_le.mpr (dimension_mono d hR (Nat.succ_le_of_lt k.2.2.isLt))))⟩

private theorem peakNumericalEntropy_rounding (hR : 0 < R) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (p : A → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) {width : ℝ} (hw : 0 < width) (r s : ℕ) :
    let q (k : HistoryScoreLabel (r + 1) (s + 1) s₀) := peakEntropyBinNumerical t m τ p width k
    let score := ∑ k, q k * peakBinScore (d := d) (R := R) width k
    let tail := ∑ k, q k * (if historyScoreGridRegular k then 0 else 1)
    score ≤ thermalPeakNumericalEntropy t m p ∧
      thermalPeakNumericalEntropy t m p ≤ score + 2 * width + tail * Real.log (D d R s₀ : ℝ) := by
  intro q score tail
  let S := historyScoreGridPaths t m τ
  let old j := surprisalGridLabel width r (p j)
  let path π := surprisalGridLabel width s (pathLaw t π m)
  let label := historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
  let w (j : ↥S × A) := p j.2 * pathLaw t j.1.val m
  let Dlog (j : ↥S × A) := Real.log (D d R (prior t j.1.val m) : ℝ)
  let f (j : ↥S × A) := min (-Real.log (p j.2) - Real.log (pathLaw t j.1.val m)) (Dlog j)
  let L := Real.log (D d R s₀ : ℝ)
  have hp_le (j : A) : p j ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ j)).trans_eq hp₁
  have hw₀ (j : ↥S × A) : 0 ≤ w j := mul_nonneg (hp j.2) (pathLaw_nonneg t hR _ _)
  have hlog (j : ↥S × A) : 0 ≤ Dlog j ∧ Dlog j ≤ L :=
    ⟨Real.log_nonneg (Nat.one_le_cast.mpr (dim_pos _ _ _)),
      Real.log_le_log (Nat.cast_pos.mpr (dim_pos _ _ _))
        (Nat.cast_le.mpr (dimension_mono d hR (Nat.sub_le _ _)))⟩
  have hwend (j : ↥S × A) : (label j).2.2.val + 1 = prior t j.1.val m := by
    have hj := historyScoreGridPaths_end t m τ _ j.1.property
    change prior t j.1.val m - 1 + 1 = prior t j.1.val m
    omega
  have hscore (j : ↥S × A) :
      peakBinScore (d := d) (R := R) width (label j) ≤ f j ∧
        f j ≤ peakBinScore (d := d) (R := R) width (label j) + 2 * width +
          (if historyScoreGridRegular (label j) then 0 else 1) * L := by
    by_cases hj : historyScoreGridRegular (label j)
    · have h := historyScoreGrid_min_error hw (p j.2) (pathLaw t j.1.val m)
        (Dlog j) (label j) hj rfl rfl
      simpa only [peakBinScore, hwend, Dlog,
        ite_eq_left hj, zero_mul, add_zero] using h
    · have hf₀ : 0 ≤ f j := le_min
        (by linarith only [Real.log_nonpos (hp j.2) (hp_le j.2),
          Real.log_nonpos (pathLaw_nonneg t hR _ _) (peakPathLaw_le_one t hR hm j.1.val)])
        (hlog j).1
      have hzero : peakBinScore (d := d) (R := R) width (label j) = 0 := by
        rw [peakBinScore, historyScoreGridLower, ite_eq_right hj, hwend, min_eq_left (hlog j).1]
      refine ⟨hzero.symm ▸ hf₀, ?_⟩
      rw [hzero, ite_eq_right hj, zero_add, one_mul]
      exact ((min_le_right _ _).trans (hlog j).2).trans (le_add_of_nonneg_left (by positivity))
  have hmass : ∑ j, w j ≤ 1 := by
    have he := peakNumericalBin_sum t m τ p width
      (fun _ : HistoryScoreLabel (r + 1) (s + 1) s₀ => 1)
    simp only [mul_one] at he
    rw [← he, peakNumericalBin_total t hR hm τ p hp₁ width r s]
    simpa only [pathEventWeight, ite_true, path_probability_sum t hR] using
      (pathEventWeight_mono t hR (G := fun _ => True) fun _ _ _ => trivial)
  have hh : thermalPeakNumericalEntropy t m p = ∑ j, w j * f j :=
    peakNumericalEntropy_fixedSuffix t hR hm τ p hp hp_le
  unfold score tail
  rw [hh, peakNumericalBin_sum, peakNumericalBin_sum]
  constructor
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hscore j).1 (hw₀ j)
  · calc
      _ ≤ ∑ j, w j * (peakBinScore (d := d) (R := R) width (label j) + 2 * width +
          (if historyScoreGridRegular (label j) then 0 else 1) * L) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hscore j).2 (hw₀ j)
      _ = (∑ j, w j * peakBinScore (d := d) (R := R) width (label j)) +
          (∑ j, w j) * (2 * width) +
          (∑ j, w j * (if historyScoreGridRegular (label j) then 0 else 1)) * L := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      _ ≤ _ := by
        have hprice := mul_le_mul_of_nonneg_right hmass (show 0 ≤ 2 * width by positivity)
        rw [one_mul] at hprice
        exact add_le_add (add_le_add_right hprice _) le_rfl


private def peakGridEntropyGood (m : ℕ) (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ)
    (p : A → ℝ) (width Λ : ℝ) (r s : ℕ) (z : Draw t) : Prop :=
  let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
  let W := (Uᴴ * U).trace.re
  let w (k : HistoryScoreLabel (r + 1) (s + 1) s₀) := peakEntropyBinBorn t m τ z V p width k / W
  let score := ∑ k, w k * peakBinScore (d := d) (R := R) width k
  let tail := historyScoreGridBornOverflow t m τ z V p width r s / W
  let B := 1 + 4 * (s₀ + 1 : ℝ) * m
  let n := Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀)
  ∀ hW : 0 < W,
    (score + 2 * Real.log W - Real.log (Λ * B) - Real.log 2 - 3 * Real.log n ≤
      thermalPeakRetainedEntropy t m τ z V hW) ∧
    thermalPeakRetainedEntropy t m τ z V hW ≤
      score + 2 * width + tail * historyScoreGridOverflowLoss t A + Real.log n

private theorem peakGridEntropyGood_probability (hR : 0 < R) (hs₀ : 0 < s₀) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {width Λ : ℝ} (hw : 0 < width) (hΛ : 0 < Λ) (r s : ℕ) :
    1 - (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ) / Λ ≤
      probabilityOf (peakGridEntropyGood t m τ V p width Λ r s) := by
  refine (historyScoreGrid_entropy t hR hs₀ hm τ V p hV hp₁ r s hw hΛ).trans
    (probabilityOf_mono fun z hz => ?_)
  let S := historyScoreGridPaths t m τ
  let old j := surprisalGridLabel width r (p j)
  let path π := surprisalGridLabel width s (pathLaw t π m)
  let e := Fintype.equivFin (HistoryScoreLabel (r + 1) (s + 1) s₀)
  let label := e ∘ historyScorePartitionLabel t S m (historyScoreGridPaths_end t m τ) old path
  let U := selectedHistoryColumn t z S m V
  let W := (Uᴴ * U).trace.re
  let f k := gramBinProbability label k U *
    min (historyScoreGridLower width (e.symm k)) (Real.log (D d R ((e.symm k).2.2.val + 1) : ℝ))
  have hscore : ∑ k, f k = ∑ k : HistoryScoreLabel (r + 1) (s + 1) s₀, peakEntropyBinBorn t m τ z V p width k / W *
      peakBinScore (d := d) (R := R) width k := by
    rw [← e.sum_comp f]
    refine Finset.sum_congr rfl fun k _ => ?_
    change gramBinProbability label (e k) U * _ = _
    have he := (historyScorePartition_purity_rank t z S m
      (historyScoreGridPaths_end t m τ) V old path k).2.2
    have he' : ((gramBinColumn label (e k) U)ᴴ * gramBinColumn label (e k) U).trace =
        ((historyScorePartitionColumn t S m V old path k z)ᴴ *
          historyScorePartitionColumn t S m V old path k z).trace := he
    simp only [Equiv.symm_apply_apply, peakBinScore, gramBinProbability, he']
    rfl
  simp only [peakGridEntropyGood]
  intro hW
  have h := hz hW
  change ((∑ k, f k) + 2 * Real.log W -
    Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) - Real.log 2 -
    3 * Real.log (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ) ≤
      thermalPeakRetainedEntropy t m τ z V hW) ∧
    thermalPeakRetainedEntropy t m τ z V hW ≤ (∑ k, f k) + 2 * width +
      (∑ k, gramBinProbability label k U * (if historyScoreGridRegular (e.symm k) then 0 else 1)) *
        historyScoreGridOverflowLoss t A +
      Real.log (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ) at h
  rw [hscore, historyScoreGrid_born_overflow_fraction t m τ z V p width r s] at h
  exact h

private theorem peakProbability_and {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    {a b : ℝ} (hp : 1 - a ≤ probabilityOf P) (hq : 1 - b ≤ probabilityOf Q) :
    1 - (a + b) ≤ probabilityOf (fun z => P z ∧ Q z) := by
  let good (i : Bool) := if i then P else Q
  let fail (i : Bool) := if i then a else b
  have h := probabilityOf_forall_fintype_lower good fail (ε := a + b)
    (fun i => by
      rw [probabilityOf_compl]
      cases i <;> simp only [good, fail, ite_true, Bool.false_eq_true, ite_false] <;> linarith)
    (by simp [fail])
  exact h.trans (probabilityOf_mono fun z hz => ⟨hz true, hz false⟩)


private theorem peakWeightedError {K : Type} [Fintype K] (w q f : K → ℝ) {δ L : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ k, |w k - q k| ≤ δ)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ L) :
    |(∑ k, w k * f k) - ∑ k, q k * f k| ≤ (Fintype.card K : ℝ) * δ * L := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : K, δ * L := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (hf k).1]
      exact mul_le_mul (h k) (hf k).2 (hf k).1 hδ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The finite entropy error from bin width, purity, weight discrepancy,
overflow and omitted zero-end histories. -/
def thermalPeakEntropyError (A : Type) [Fintype A] (m r s : ℕ)
    (width Λ δ tail lost : ℝ) : ℝ :=
  let n := (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ)
  Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) + 3 * Real.log 2 + 3 * Real.log n +
    2 * width + 2 * tail * historyScoreGridOverflowLoss t A +
    (5 * n * δ + 2 * lost + tail) * Real.log (D d R s₀ : ℝ)

private theorem peakEntropy_error_of_events (hR : 0 < R) (hs₀ : 0 < s₀) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (z : Draw t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {width Λ δ η lost : ℝ} (hw : 0 < width) (hΛ : 1 ≤ Λ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (r s : ℕ)
    (hlost : pathEventWeight t (fun π => prior t π m = 0) ≤ lost)
    (hsmall : (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ) * δ + lost ≤ 1 / 2)
    (hdisc : ∀ i : Fin (r + 1),
      matrixHistoryDiscrepancy t z (peakOldBinDensity V p (peakGridOld p r width i)) m 0 ≤ δ)
    (htail : historyScoreGridBornOverflow t m τ z V p width r s ≤ η)
    (hgood : peakGridEntropyGood t m τ V p width Λ r s z) :
    let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
    ∃ hW : 0 < (Uᴴ * U).trace.re,
      |thermalPeakRetainedEntropy t m τ z V hW - thermalPeakNumericalEntropy t m p| ≤
        thermalPeakEntropyError t A m r s width Λ δ η lost := by
  intro U
  let K := HistoryScoreLabel (r + 1) (s + 1) s₀
  let n := (Fintype.card K : ℝ)
  let W := (Uᴴ * U).trace.re
  let L := Real.log (D d R s₀ : ℝ)
  let J := historyScoreGridOverflowLoss t A
  let w (k : K) := peakEntropyBinBorn t m τ z V p width k
  let q (k : K) := peakEntropyBinNumerical t m τ p width k
  let f (k : K) := peakBinScore (d := d) (R := R) width k
  let g (k : K) := if historyScoreGridRegular k then (0 : ℝ) else 1
  let Uscore := ∑ k, w k * f k
  let Qscore := ∑ k, q k * f k
  let Qtail := ∑ k, q k * g k
  have hp := peakOldWeight_nonneg V p hV
  have hJ := historyScoreGridOverflowLoss_nonneg t A
  have hL : 0 ≤ L := Real.log_nonneg (Nat.one_le_cast.mpr (dim_pos _ _ _))
  have hn₁ : 1 ≤ n := by
    have hpos : 0 < Fintype.card K := by
      dsimp only [K]
      rw [historyScoreGrid_label_count]
      positivity
    exact Nat.one_le_cast.mpr hpos
  have hlogn := Real.log_nonneg hn₁
  have hlogB : 0 ≤ Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hΛ (le_add_of_nonneg_right (by positivity)))
  have hlog₂ := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hlost₀ : 0 ≤ pathEventWeight t (fun π => prior t π m = 0) := by
    refine Finset.sum_nonneg fun π _ => ?_
    split_ifs
    · exact path_probability_nonneg t hR π
    · exact le_rfl
  have hsumq : (∑ k, q k) = pathEventWeight t (fun π => 0 < prior t π m) :=
    peakNumericalBin_total t hR hm τ p hp₁ width r s
  have hq₁ : (∑ k, q k) ≤ 1 := by linarith only [hsumq, peakPositiveEnd_complement t hR m, hlost₀]
  have hq₀ (k : K) : 0 ≤ q k := mul_nonneg
    (Finset.sum_nonneg fun j _ => hp j) (Finset.sum_nonneg fun π _ => pathLaw_nonneg t hR π m)
  have hWsum : ∑ k, w k = W := peakBinBorn_total t m τ z V p width r s
  have hbin (k : K) : |w k - q k| ≤ δ := by
    let I := peakGridOld p r width k.1
    have hI₀ : 0 ≤ ∑ j ∈ I, p j := Finset.sum_nonneg fun j _ => hp j
    have hI₁ : (∑ j ∈ I, p j) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun j _ _ => hp j)).trans_eq hp₁
    refine (peakEntropyBin_error t hm τ z V p hV width k).trans ?_
    exact (mul_le_mul_of_nonneg_left (hdisc k.1) hI₀).trans (mul_le_of_le_one_left hδ hI₁)
  have hmass : |W - 1| ≤ n * δ + lost := by
    have h := peakWeightedError w q (fun _ => 1) hδ hbin (L := 1)
      (fun _ => ⟨zero_le_one, le_rfl⟩)
    simp only [mul_one, hWsum] at h
    calc
      _ = |(W - ∑ k, q k) + ((∑ k, q k) - 1)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans
        (add_le_add h (by rw [abs_of_nonpos (sub_nonpos.mpr hq₁)]
                          linarith only [hsumq, peakPositiveEnd_complement t hR m, hlost]))
  have hWhalf : 1 / 2 ≤ W := by linarith only [(abs_le.mp hmass).1, hsmall]
  have hW : 0 < W := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hWhalf
  refine ⟨hW, ?_⟩
  have hf := peakBinScore_bounds (d := d) hR hw.le (r := r) (s := s) (s₀ := s₀)
  have hround := peakNumericalEntropy_rounding t hR hm τ p hp hp₁ hw r s
  change Qscore ≤ thermalPeakNumericalEntropy t m p ∧
    thermalPeakNumericalEntropy t m p ≤ Qscore + 2 * width + Qtail * L at hround
  have hQscore₀ : 0 ≤ Qscore := Finset.sum_nonneg fun i _ => mul_nonneg (hq₀ i) (hf i).1
  have hQscore₁ : Qscore ≤ L := by
    calc
      _ ≤ ∑ k, q k * L := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i).2 (hq₀ i)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hL hq₁
  have hraw : |Uscore - Qscore| ≤ n * δ * L := peakWeightedError w q f hδ hbin hf
  have hnorm : |Uscore / W - Qscore| ≤ (4 * n * δ + 2 * lost) * L := by
    rw [div_sub' hW.ne', abs_div, abs_of_pos hW]
    apply (div_le_iff₀ hW).mpr
    have hleft := (abs_add_le (Uscore - Qscore) ((1 - W) * Qscore)).trans (add_le_add hraw
      (show |(1 - W) * Qscore| ≤ (n * δ + lost) * L by
        rw [abs_mul, abs_sub_comm 1 W, abs_of_nonneg hQscore₀]
        exact mul_le_mul hmass hQscore₁ hQscore₀ ((abs_nonneg _).trans hmass)))
    have hprice : 0 ≤ (4 * n * δ + 2 * lost) * L := by
      have hlost' := hlost₀.trans hlost
      have hn₀ := zero_le_one.trans hn₁
      positivity
    calc
      _ = |(Uscore - Qscore) + (1 - W) * Qscore| := by congr 1; ring
      _ ≤ _ := hleft.trans_eq (show n * δ * L + (n * δ + lost) * L =
        (4 * n * δ + 2 * lost) * L * (1 / 2) by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left hWhalf hprice
  have htailNum : Qtail ≤ η + n * δ := by
    have h := peakWeightedError w q g hδ hbin (L := 1)
      (fun k => by dsimp only [g]; split_ifs <;> norm_num)
    change |(∑ k, w k * g k) - Qtail| ≤ n * δ * 1 at h
    have hsum : ∑ k, w k * g k = historyScoreGridBornOverflow t m τ z V p width r s :=
      Finset.sum_congr rfl fun k _ => by
        dsimp only [g, w, historyScoreGridBornOverflow, peakEntropyBinBorn]
        split_ifs <;> simp
    rw [hsum, mul_one] at h
    linarith only [(abs_le.mp h).1, htail]
  have htailBorn : historyScoreGridBornOverflow t m τ z V p width r s / W ≤ 2 * η := by
    apply (div_le_iff₀ hW).mpr
    have hh := mul_le_mul_of_nonneg_left hWhalf (show 0 ≤ 2 * η by positivity)
    exact htail.trans (by linarith only [hh])
  have hlogW : -Real.log 2 ≤ Real.log W := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hWhalf
    rwa [one_div, Real.log_inv] at h
  have h := hgood hW
  change ((∑ k, w k / W * f k) + 2 * Real.log W -
    Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) - Real.log 2 - 3 * Real.log n ≤
      thermalPeakRetainedEntropy t m τ z V hW) ∧
    thermalPeakRetainedEntropy t m τ z V hW ≤ (∑ k, w k / W * f k) + 2 * width +
      (historyScoreGridBornOverflow t m τ z V p width r s / W) * J + Real.log n at h
  have hnormSum : (∑ k, w k / W * f k) = Uscore / W := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, Uscore]
  rw [hnormSum] at h
  have htBorn := mul_le_mul_of_nonneg_right htailBorn hJ
  have htNum := mul_le_mul_of_nonneg_right htailNum hL
  have hextra : 0 ≤ (n * δ + η) * L := by
    have hn₀ := zero_le_one.trans hn₁
    positivity
  dsimp only [thermalPeakEntropyError]
  change |thermalPeakRetainedEntropy t m τ z V hW - thermalPeakNumericalEntropy t m p| ≤
    Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) + 3 * Real.log 2 + 3 * Real.log n +
      2 * width + 2 * η * J + (5 * n * δ + 2 * lost + η) * L
  exact abs_le.mpr ⟨by
    linarith only [h.1, hlogW, (abs_le.mp hnorm).1, hround.2, htNum,
      mul_nonneg (show 0 ≤ 2 * η by positivity) hJ],
    by linarith only [h.2, (abs_le.mp hnorm).2, hround.1, htBorn,
      hlogB, hlog₂, hlogn, hextra]⟩


/-- With one finite design draw, all the prefix entropies up to the supplied
horizon agree with the independent numerical old/path score to the stated
error. The path floor enters only through the classical exit bound. -/
theorem thermalPeakRetainedEntropy_allPrefixes (hR : 0 < R) (hs₀ : 0 < s₀)
    {last floor : ℕ} (hlast : last ≤ t.slots * t.rounds) (hfloor : 0 < floor)
    (τ : Path t) (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (hp₁ : ∑ j, p j = 1)
    {b a η width Λ : ℝ} (ha : 0 < a) (hη : 0 < η) (hw : 0 < width) (hΛ : 1 ≤ Λ)
    (hb : ∀ m ≤ last, pathEventWeight t (fun π => prior t π m < floor) ≤ b)
    (r s : ℕ)
    (hsmall : (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ) *
      (2 * a + 2 * b) + b ≤ 1 / 2) :
    let n := (Fintype.card (HistoryScoreLabel (r + 1) (s + 1) s₀) : ℝ)
    let price := (r + 1 : ℝ) * (last + 1) *
      ((last : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / a ^ 2)
    let overflow := n * ((Fintype.card A : ℝ) * Real.exp (-(r : ℝ) * width) +
      (Fintype.card (Path t) : ℝ) * Real.exp (-(s : ℝ) * width)) / η
    1 - (price + (last + 1) * (n / Λ + overflow)) ≤
      probabilityOf (fun z : Draw t => ∀ m ≤ last,
        let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
        ∃ hW : 0 < (Uᴴ * U).trace.re,
          |thermalPeakRetainedEntropy t m τ z V hW - thermalPeakNumericalEntropy t m p| ≤
            thermalPeakEntropyError t A m r s width Λ (2 * a + 2 * b) η b) := by
  intro n price overflow
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let ρ (i : Fin (r + 1)) := peakOldBinDensity V p (peakGridOld p r width i)
  let Dgood (z : Draw t) := ∀ i m, m ≤ last → matrixHistoryDiscrepancy t z (ρ i) m 0 ≤
    2 * a + 2 * b
  let Cgood (m : Fin (last + 1)) (z : Draw t) := peakGridEntropyGood t m.val τ V p width Λ r s z ∧
    historyScoreGridBornOverflow t m.val τ z V p width r s < η
  have hb₀ : 0 ≤ b := (show 0 ≤ pathEventWeight t (fun π => prior t π 0 < floor) from
    Finset.sum_nonneg fun π _ => by split_ifs; exacts [path_probability_nonneg t hR π, le_rfl]).trans
      (hb 0 (Nat.zero_le _))
  have hD : 1 - price ≤ probabilityOf Dgood := by
    have h := matrixHistoryDiscrepancy_full_simultaneous t hR ρ
      (fun i => (peakOldBinDensity_spec V p hV hp₁ (peakGridOld p r width i)).1)
      (fun i => (peakOldBinDensity_spec V p hV hp₁ (peakGridOld p r width i)).2)
      hlast floor ha (fun _ => b) (fun m hm => hb m hm)
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, price, Dgood] using h
  have hC (m : Fin (last + 1)) : 1 - (n / Λ + overflow) ≤ probabilityOf (Cgood m) := by
    have hm := (Nat.le_of_lt_succ m.isLt).trans hlast
    refine peakProbability_and _ _
      (peakGridEntropyGood_probability t hR hs₀ hm τ V p hV hp₁ hw (zero_lt_one.trans_le hΛ) r s) ?_
    refine le_trans ?_ (historyScoreGrid_born_overflow_event t hR hm τ V p hV hp₁ hw hη r s)
    have hcard : ((historyScoreGridPaths t m.val τ).card : ℝ) ≤ Fintype.card (Path t) :=
      Nat.cast_le.mpr (Finset.card_le_univ _)
    have hexp := mul_le_mul_of_nonneg_right hcard (Real.exp_pos (-(s : ℝ) * width)).le
    have ho := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right hexp ((Fintype.card A : ℝ) * Real.exp (-(r : ℝ) * width)))
      (show 0 ≤ n by dsimp [n]; positivity)) hη.le
    rw [← historyScoreGrid_label_count] at ⊢
    exact sub_le_sub_left ho _
  have hall : 1 - (last + 1 : ℝ) * (n / Λ + overflow) ≤
      probabilityOf (fun z => ∀ m, Cgood m z) := by
    refine probabilityOf_forall_fintype_lower Cgood (fun _ => n / Λ + overflow) (fun m => ?_) ?_
    · rw [probabilityOf_compl]
      linarith only [hC m]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, le_rfl]
  refine (peakProbability_and _ _ hD hall).trans (probabilityOf_mono fun z hz m hm => ?_)
  have hcut := hz.2 ⟨m, Nat.lt_succ_of_le hm⟩
  have hlost : pathEventWeight t (fun π => prior t π m = 0) ≤ b := by
    refine (pathEventWeight_mono t hR (G := fun π => prior t π m < floor)
      (fun π _ hp => by simpa only [hp] using hfloor)).trans (hb m hm)
  exact peakEntropy_error_of_events t hR hs₀ (hm.trans hlast) τ z V p hV hp₁ hw hΛ
    (by positivity) hη.le r s hlost hsmall (fun i => hz.1 i m hm) hcut.2.le hcut.1


private theorem peakPow_mono {R : ℝ} (hR : 1 ≤ R) {a b : ℕ} (hab : a ≤ b) :
    R ^ a ≤ R ^ b :=
  pow_le_pow_right₀ hR hab

private theorem peakEntropy_counts {M B : ℝ} (hR : 1 ≤ R) (_hM : 0 ≤ M) (hB : 0 ≤ B)
    (hstart : massLevel d R s₀ / R ≤ M) (hround : (t.rounds : ℝ) ≤ B * R ^ 2)
    (hA : Fintype.card A ≤ D d R s₀) :
    let S := M / d.δ + 1
    let P := (d.list.card : ℝ) / d.δ * B + 1
    let L := d.rate * M ^ 2
    let J := L + P * S + 2
    (s₀ : ℝ) + 1 ≤ S * R ^ 2 ∧
      (t.slots : ℝ) * t.rounds + 1 ≤ P * R ^ 4 ∧
      Real.log (D d R s₀ : ℝ) ≤ L * R ^ 2 ∧ historyScoreGridOverflowLoss t A ≤ J * R ^ 6 := by
  intro S P L J
  have hR₀ := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hR₂ := sq_pos_of_pos hR₀
  have hstart' : massLevel d R s₀ ≤ M * R := (div_le_iff₀ hR₀).mp hstart
  have hs₀ : (s₀ : ℝ) ≤ M / d.δ * R ^ 2 := by
    have h := hstart'
    unfold massLevel gap at h
    rw [← mul_div_assoc] at h
    have h := (div_le_iff₀ hR₀).mp h
    rw [show M / d.δ * R ^ 2 = ((M * R) * R) / d.δ by ring]
    exact (le_div_iff₀ hδ).mpr h
  have hs : (s₀ : ℝ) + 1 ≤ S * R ^ 2 := by
    calc
      _ ≤ M / d.δ * R ^ 2 + R ^ 2 := add_le_add hs₀ (one_le_pow₀ hR)
      _ = _ := by dsimp only [S]; ring
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR₀).trans (by linarith)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := calc
    _ ≤ Real.log R ^ 2 / d.δ := Nat.floor_le (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR) hlog 2) hδ.le
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    calc
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by ring
  have hports : (t.slots : ℝ) * t.rounds + 1 ≤ P * R ^ 4 := by
    calc
      _ ≤ ((d.list.card : ℝ) / d.δ * R ^ 2) * (B * R ^ 2) + R ^ 4 :=
        add_le_add (mul_le_mul hslots hround (Nat.cast_nonneg _) (by positivity)) (one_le_pow₀ hR)
      _ = _ := by dsimp only [P]; ring
  have hdim : Real.log (D d R s₀ : ℝ) ≤ L * R ^ 2 := by
    have hexp : (D d R s₀ : ℝ) ≤ Real.exp (d.rate * massLevel d R s₀ ^ 2) :=
      Nat.floor_le (Real.exp_pos _).le
    calc
      _ ≤ Real.log (Real.exp (d.rate * massLevel d R s₀ ^ 2)) :=
        Real.log_le_log (Nat.cast_pos.mpr (dim_pos _ _ _)) hexp
      _ = d.rate * massLevel d R s₀ ^ 2 := Real.log_exp _
      _ ≤ d.rate * (M * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold massLevel gap; positivity) hstart' 2) hr.le
      _ = _ := by dsimp only [L]; ring
  refine ⟨hs, hports, hdim, ?_⟩
  have h₂ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hD₁ : (1 : ℝ) ≤ D d R s₀ := Nat.one_le_cast.mpr (dim_pos _ _ _)
  have hOld : Real.log ((Fintype.card A : ℝ) + 1) ≤ 1 + L * R ^ 2 := calc
    _ ≤ Real.log (2 * (D d R s₀ : ℝ)) :=
      Real.log_le_log (by positivity) (by
        have ha : (Fintype.card A : ℝ) ≤ D d R s₀ := Nat.cast_le.mpr hA
        linarith only [ha, hD₁])
    _ = Real.log 2 + Real.log (D d R s₀ : ℝ) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := add_le_add h₂ hdim
  have hPath₁ : (1 : ℝ) ≤ Fintype.card (Path t) :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)
  have hPath : Real.log (Fintype.card (Path t) : ℝ) ≤ P * S * R ^ 6 := by
    change Real.log (Fintype.card (t.Port → Fin (s₀ + 1)) : ℝ) ≤ _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Nat.cast_mul]
    have hlogS : Real.log ((s₀ + 1 : ℕ) : ℝ) ≤ S * R ^ 2 := by
      push_cast
      exact ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans hs
    have hlogS₀ : 0 ≤ Real.log ((s₀ + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos s₀)
    calc
      _ ≤ (P * R ^ 4) * (S * R ^ 2) :=
        mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hports) hlogS hlogS₀
          (by dsimp [P]; positivity)
      _ = _ := by ring
  have hPath' : Real.log ((Fintype.card (Path t) : ℝ) + 1) ≤ 1 + P * S * R ^ 6 := calc
    _ ≤ Real.log (2 * (Fintype.card (Path t) : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith only [hPath₁])
    _ = Real.log 2 + Real.log (Fintype.card (Path t) : ℝ) := Real.log_mul (by norm_num)
      (zero_lt_one.trans_le hPath₁).ne'
    _ ≤ _ := add_le_add h₂ hPath
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hscaled := mul_le_mul_of_nonneg_left (peakPow_mono hR (by norm_num : 2 ≤ 6)) hL
  unfold historyScoreGridOverflowLoss
  rw [Real.log_mul (by positivity) (by positivity)]
  have hp : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ hR
  dsimp only [J]
  linarith only [hOld, hPath', hscaled, hp, show (L + P * S + 2) * R ^ 6 =
    L * R ^ 6 + P * S * R ^ 6 + 2 * R ^ 6 by ring]

private theorem peakExp_absorbs_powers {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ k * Real.exp (-(c * R ^ 2))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) c hc).comp
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  change (R ^ 2) ^ ((k : ℝ) / 2) * Real.exp (-c * R ^ 2) = _
  rw [← Real.rpow_natCast_mul hR, show ((2 : ℕ) : ℝ) * (k / 2) = k by push_cast; ring,
    Real.rpow_natCast, neg_mul]


/-- The mean log dimension uses the same histories as the numerical
surprisal. -/
def thermalPeakMeanCapacity (m : ℕ) : ℝ :=
  ∑ π : Path t, probability t π * Real.log (D d R (prior t π m) : ℝ)

/-- Average the clipped score over the independent old-column law. -/
def thermalPeakOldClippedMean (m : ℕ) (p : A → ℝ) (shift : ℝ) : ℝ :=
  ∑ j, p j * thermalPeakClippedMean t m (-Real.log (p j)) R shift

/-- Mean absolute error in a proposed shift of the normalized score,
coupling the two prefixes on the same actual path. -/
def thermalPeakScoreShiftError (cut neighbor : ℕ) (shift : ℝ) : ℝ :=
  ∑ π : Path t, probability t π *
    |(thermalPeakScore t neighbor 0 π - thermalPeakScore t cut 0 π) / R - shift|

theorem thermalPeakNumericalEntropy_eq_capacity_add_clipped (hR : 0 < R) (m : ℕ)
    (p : A → ℝ) (hp₁ : ∑ j, p j = 1) :
    thermalPeakNumericalEntropy t m p / R =
      thermalPeakMeanCapacity t m / R + thermalPeakOldClippedMean t m p 0 := by
  let L (π : Path t) : ℝ := Real.log (D d R (prior t π m) : ℝ)
  have h (j : A) (π : Path t) :
      min (-Real.log (p j) - Real.log (pathLaw t π m)) (L π) / R =
        L π / R + min (thermalPeakScore t m (-Real.log (p j)) π / R) 0 := by
    rw [show (0 : ℝ) = 0 / R from (zero_div _).symm, min_div_div_right hR.le, ← add_div,
      ← min_add_add_left]
    congr 1
    congr 1
    · dsimp only [thermalPeakScore, L]
      ring
    · exact (add_zero _).symm
  unfold thermalPeakNumericalEntropy thermalPeakMeanCapacity thermalPeakOldClippedMean
    thermalPeakClippedMean
  simp only [Finset.sum_div, mul_div_assoc, add_zero]
  change (∑ j, p j * ∑ π : Path t, probability t π *
    (min (-Real.log (p j) - Real.log (pathLaw t π m)) (L π) / R)) = _
  simp_rw [h, mul_add, Finset.sum_add_distrib]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hp₁, one_mul]

private theorem peakOldClippedMean_shift (hR : 0 < R) (cut neighbor : ℕ)
    (p : A → ℝ) (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) (shift : ℝ) :
    |thermalPeakOldClippedMean t neighbor p 0 - thermalPeakOldClippedMean t cut p shift| ≤
      thermalPeakScoreShiftError t cut neighbor shift := by
  let f (j : A) (π : Path t) :=
    min (thermalPeakScore t neighbor (-Real.log (p j)) π / R) 0 -
      min (thermalPeakScore t cut (-Real.log (p j)) π / R + shift) 0
  let g (π : Path t) := |(thermalPeakScore t neighbor 0 π - thermalPeakScore t cut 0 π) / R - shift|
  have hmin (j : A) (π : Path t) : |f j π| ≤ g π := by
    have h := abs_min_sub_min_le_max (thermalPeakScore t neighbor (-Real.log (p j)) π / R)
      0 (thermalPeakScore t cut (-Real.log (p j)) π / R + shift) 0
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h
    refine h.trans_eq (congrArg abs ?_)
    dsimp only [g, thermalPeakScore]
    rw [sub_add_eq_sub_sub, ← sub_div]
    congr 2
    ring
  unfold thermalPeakOldClippedMean thermalPeakClippedMean thermalPeakScoreShiftError
  simp only [add_zero, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ j, |p j * ∑ π, probability t π * f j π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p j * ∑ π, probability t π * g π := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (hp j)]
      apply mul_le_mul_of_nonneg_left _ (hp j)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => by
        have hπ := path_probability_nonneg t hR π
        rw [abs_mul, abs_of_nonneg hπ]
        exact mul_le_mul_of_nonneg_left (hmin j π) hπ)
    _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]

/-- On a common Born event, one signed neighbor test has the two endpoint
entropy errors, the numerical capacity increment error and the numerical
score increment error. Apply with both signs of the date offset. -/
theorem thermalPeakEntropy_neighbor_proxy (hR : 0 < R) (cut neighbor : ℕ)
    (p : A → ℝ) (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1)
    {Sc Sn eCut eNeighbor a b u : ℝ}
    (hcut : |Sc - thermalPeakNumericalEntropy t cut p| ≤ eCut)
    (hneighbor : |Sn - thermalPeakNumericalEntropy t neighbor p| ≤ eNeighbor) :
    |(Sn - Sc) / R - (-a * u + thermalPeakOldClippedMean t cut p ((a + b) * u) -
      thermalPeakOldClippedMean t cut p 0)| ≤
      (eCut + eNeighbor) / R +
        |(thermalPeakMeanCapacity t neighbor - thermalPeakMeanCapacity t cut) / R + a * u| +
        thermalPeakScoreShiftError t cut neighbor ((a + b) * u) := by
  have hdiff : |(Sn - Sc) / R -
      (thermalPeakNumericalEntropy t neighbor p - thermalPeakNumericalEntropy t cut p) / R| ≤
      (eCut + eNeighbor) / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    apply div_le_div_of_nonneg_right _ hR.le
    rw [show Sn - Sc - (thermalPeakNumericalEntropy t neighbor p -
      thermalPeakNumericalEntropy t cut p) = (Sn - thermalPeakNumericalEntropy t neighbor p) -
      (Sc - thermalPeakNumericalEntropy t cut p) by ring]
    exact (abs_sub _ _).trans ((add_le_add hneighbor hcut).trans_eq (add_comm _ _))
  let M := thermalPeakOldClippedMean t cut p
  let N := thermalPeakOldClippedMean t neighbor p 0
  let z := (a + b) * u
  let E := (Sn - Sc) / R -
    (thermalPeakNumericalEntropy t neighbor p - thermalPeakNumericalEntropy t cut p) / R
  let C := (thermalPeakMeanCapacity t neighbor - thermalPeakMeanCapacity t cut) / R + a * u
  have heq : (Sn - Sc) / R - (-a * u + M z - M 0) = (E + C) + (N - M z) := by
    dsimp only [E, C, M, N]
    simp only [sub_div, thermalPeakNumericalEntropy_eq_capacity_add_clipped t hR _ p hp₁]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hdiff le_rfl))
    (peakOldClippedMean_shift t hR cut neighbor p hp hp₁ z))


/-- Unit-width bins and the integer ceiling of `R⁸` give an entropy
error of order at most `1 + log R` simultaneously at all prefixes up to
any eligible live horizon. The common design failure probability tends
to zero. -/
theorem thermalPeakRetainedEntropy_eventually_allPrefixes {d : Mesh} {F : Barrier}
    {M B lo : ℝ} (hM : d.θ ≤ M) (hB : 0 < B) (hlo : 0 < lo) (hlive : lo < d.θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {last : ℕ}, last ≤ t.slots * t.rounds →
        thermalPrefixDate t last ≤ t.endDate →
        ∀ {A : Type} [Fintype A], Fintype.card A ≤ D d R s₀ → ∀ (τ : Path t)
          (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ),
          Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ)) → (∑ j, p j) = 1 →
          1 - ε ≤ probabilityOf (fun z : Draw t => ∀ m ≤ last,
            let U := selectedHistoryColumn t z (historyScoreGridPaths t m τ) m V
            ∃ hW : 0 < (Uᴴ * U).trace.re,
              |thermalPeakRetainedEntropy t m τ z V hW - thermalPeakNumericalEntropy t m p| ≤
                C * (1 + Real.log R)) := by
  obtain ⟨ε₀, W₀, K, η, _, _, hK, hη, hmass⟩ :=
    thermalMassWindow_allPrefixes_uniform (d := d) (F := F) hlo hlive hM hB
  let c := η ^ 2 * B / (4 * K)
  let cD := d.rate * lo ^ 2
  let S := M / d.δ + 1
  let P := (d.list.card : ℝ) / d.δ * B + 1
  let L := d.rate * M ^ 2
  let J := L + P * S + 2
  let N := 9 * S
  let Bc := 1 + 4 * S * P
  let C₀ := Real.log Bc + 3 * Real.log 2 + 3 * Real.log N + 2 + 2 * J + (20 * N + 3) * L
  let C := C₀ + 90
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hM₀ : 0 ≤ M := d.positive.2.2.2.1.1.le.trans hM
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcD : 0 < cD := by dsimp only [cD]; positivity
  have hS : 1 ≤ S := by dsimp only [S]; exact le_add_of_nonneg_left (by positivity)
  have hP : 1 ≤ P := by dsimp only [P]; exact le_add_of_nonneg_left (by positivity)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hN : 1 ≤ N := (show (1 : ℝ) ≤ 9 * 1 by norm_num).trans
    (mul_le_mul_of_nonneg_left hS (by norm_num))
  have hBc : 1 ≤ Bc := by dsimp only [Bc]; exact le_add_of_nonneg_right (by positivity)
  have hC₀ : 0 ≤ C₀ := by
    have := Real.log_nonneg hN
    have := Real.log_nonneg hBc
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp only [C₀]
    positivity
  refine ⟨C, by dsimp only [C]; positivity, fun ε hε => ?_⟩
  have hfloorTail := (peakExp_absorbs_powers hc 34).const_mul (2 * P)
  have hprice := (peakExp_absorbs_powers hcD 82).const_mul (12 * P ^ 3 * S)
  have htail := (peakExp_absorbs_powers (by norm_num : (0 : ℝ) < 1) 52).const_mul (2 * P * N)
  have hentropy := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 8 ≠ 0))).const_mul
    (P * N)
  have hsmall := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 12 ≠ 0))).const_mul
    (4 * N + 1)
  have hbig := (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (J + 1))
  have hfail := (hprice.add (hentropy.add htail))
  have hfail' := hfail.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmass, thermalMassFloor_dimension d hlo,
    hbig, hfloorTail.eventually (gt_mem_nhds (show 2 * P * 0 < (1 : ℝ) by simp)), hsmall.eventually
      (gt_mem_nhds (show (4 * N + 1) * 0 < (1 : ℝ) / 2 by simp)), hfail'] with
    R hR hmassR hdim hJbig hbtail hsmallR hfailR
  intro s₀ t hstart hround last hlast hdate A _ hA τ V p hV hp₁
  have hR₀ := zero_lt_one.trans_le hR
  have hs₀ : 0 < s₀ := by
    have hx := (t.solution.2.2.2 120 ⟨le_rfl, t.solution.1.le⟩).1
    rw [t.solution.2.1] at hx
    by_contra! hn
    have he := Nat.eq_zero_of_le_zero hn
    rw [he, massLevel, Nat.cast_zero, zero_mul, zero_div] at hx
    exact d.positive.2.2.2.1.1.not_ge hx
  let q := ⌈R ^ 8⌉₊
  let n := (Fintype.card (HistoryScoreLabel (q + 1) (q + 1) s₀) : ℝ)
  let a := 1 / R ^ 30
  let Λ := R ^ 30
  let floor := thermalMassFloor d lo R
  have ha : 0 < a := by dsimp only [a]; positivity
  have hΛ : 1 ≤ Λ := one_le_pow₀ hR
  obtain ⟨hs, hports, hcap, hJcap⟩ := peakEntropy_counts t hR hM₀ hB.le hstart hround hA
  change (s₀ : ℝ) + 1 ≤ S * R ^ 2 at hs
  change (t.slots : ℝ) * t.rounds + 1 ≤ P * R ^ 4 at hports
  change Real.log (D d R s₀ : ℝ) ≤ L * R ^ 2 at hcap
  change historyScoreGridOverflowLoss t A ≤ J * R ^ 6 at hJcap
  have hlast' : (last : ℝ) + 1 ≤ P * R ^ 4 := by
    refine le_trans ?_ hports
    exact_mod_cast Nat.add_le_add_right hlast 1
  have hq : (q : ℝ) + 1 ≤ 3 * R ^ 8 := by
    have hq := Nat.ceil_lt_add_one (show 0 ≤ R ^ 8 by positivity)
    have hp : (1 : ℝ) ≤ R ^ 8 := one_le_pow₀ hR
    dsimp only [q]
    linarith only [hq, hp]
  have hn : n ≤ N * R ^ 18 := by
    dsimp only [n]
    rw [historyScoreGrid_label_count, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (3 * R ^ 8) * (3 * R ^ 8) * (S * R ^ 2) :=
        mul_le_mul (mul_le_mul hq hq (by positivity) (by positivity))
          ((le_add_of_nonneg_right zero_le_one).trans hs) (by positivity) (by positivity)
      _ = _ := by dsimp only [N]; ring
  have hn₀ : 0 < n := by
    dsimp only [n]
    rw [historyScoreGrid_label_count]
    exact Nat.cast_pos.mpr (by positivity)
  have hb : ∀ m ≤ last, pathEventWeight t (fun π => prior t π m < floor) ≤ a := by
    intro m hm
    have hflow := (t.solution.2.2.2 _ (thermalPrefixDate_mem t hR₀ hm hdate)).1
    have ht := hmassR t hstart hround (hm.trans hlast)
      ((thermalPrefixDate_monotone t hR₀ hm).trans hdate) hflow hη.le le_rfl
    have hstep : pathEventWeight t (fun π => prior t π m < floor) ≤
        (m + 1 : ℝ) * (2 * Real.exp (-(c * R ^ 2))) := by
      refine (pathEventWeight_mono t hR₀ (G := fun π => ∃ j : Fin (m + 1),
        prior t π j.val < floor ∨ (η * (B * R ^ 2) + ε₀) * Real.exp W₀ <
          |d.δ * (prior t π j.val : ℝ) - thermalPrefixReference t j.val|)
        (fun π _ hp => ⟨⟨m, Nat.lt_succ_self m⟩, Or.inl hp⟩)).trans ?_
      rw [show c * R ^ 2 = η ^ 2 * (B * R ^ 2) / (4 * K) by dsimp only [c]; ring]
      exact ht
    refine hstep.trans ?_
    have h1 : (m : ℝ) + 1 ≤ P * R ^ 4 :=
      (show (m : ℝ) + 1 ≤ (last : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hm 1).trans hlast'
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    apply (le_div_iff₀ (show 0 < R ^ 30 by positivity)).mpr
    change 2 * P * (R ^ 34 * Real.exp (-(c * R ^ 2))) < 1 at hbtail
    linarith only [hbtail, show P * R ^ 4 * (2 * Real.exp (-(c * R ^ 2))) * R ^ 30 =
      2 * P * (R ^ 34 * Real.exp (-(c * R ^ 2))) by ring]
  have hsmall' : n * (2 * a + 2 * a) + a ≤ 1 / 2 := by
    have ht : (4 * N + 1) / R ^ 12 < 1 / 2 := by
      simpa only [Function.comp_def, inv_eq_one_div, mul_one_div, mul_zero] using hsmallR
    calc
      _ ≤ (N * R ^ 18) * (2 * a + 2 * a) + R ^ 18 / R ^ 30 :=
        add_le_add (mul_le_mul_of_nonneg_right hn (by positivity))
          (div_le_div_of_nonneg_right (one_le_pow₀ hR) (by positivity))
      _ = (4 * N + 1) / R ^ 12 := by dsimp only [a]; field_simp; ring
      _ ≤ _ := ht.le
  have hfloor₀ : 0 < floor := by
    by_contra! h
    have hf := (thermalMassFloor_bounds d hlo.le hR₀).1
    rw [show thermalMassFloor d lo R = 0 from Nat.eq_zero_of_le_zero h,
      massLevel, Nat.cast_zero, zero_mul, zero_div] at hf
    exact hlo.not_ge hf
  have h := thermalPeakRetainedEntropy_allPrefixes t hR₀ hs₀ hlast hfloor₀ τ V p hV hp₁
    ha ha (show 0 < (1 : ℝ) by norm_num) hΛ hb q q hsmall'
  dsimp only at h
  have hfailbound : 1 - ε ≤ 1 -
      ((q + 1 : ℝ) * (last + 1) *
        ((last : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / a ^ 2) +
      (last + 1) * (n / Λ + n * ((Fintype.card A : ℝ) * Real.exp (-(q : ℝ) * 1) +
        (Fintype.card (Path t) : ℝ) * Real.exp (-(q : ℝ) * 1)) / a)) := by
    have hf : 0 < (D d R floor : ℝ) := Nat.cast_pos.mpr (dim_pos _ _ _)
    have hDinv : (D d R floor : ℝ)⁻¹ ≤ 2 * Real.exp (-(cD * R ^ 2)) := by
      have hd := hdim.2
      change Real.exp (d.rate * lo ^ 2 * R ^ 2) / 2 ≤ (D d R floor : ℝ) at hd
      refine (inv_anti₀ (by positivity) hd).trans_eq ?_
      rw [inv_div, Real.exp_neg, div_eq_mul_inv]
    have hlp : (last : ℝ) ≤ P * R ^ 4 := (le_add_of_nonneg_right zero_le_one).trans hlast'
    have hpr : (q + 1 : ℝ) * (last + 1) *
        ((last : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / a ^ 2) ≤
        12 * P ^ 3 * S * (R ^ 82 * Real.exp (-(cD * R ^ 2))) := by
      calc
        _ = ((q + 1 : ℝ) * (last + 1)) *
            ((last : ℝ) ^ 2 * (2 * (s₀ + 1) * (D d R floor : ℝ)⁻¹)) * R ^ 60 := by
          dsimp only [a]; field_simp
        _ ≤ ((3 * R ^ 8) * (P * R ^ 4)) *
            ((P * R ^ 4) ^ 2 * (2 * (S * R ^ 2) * (2 * Real.exp (-(cD * R ^ 2))))) *
              R ^ 60 := by
          gcongr
        _ = _ := by ring
    have hpu : (last + 1 : ℝ) * (n / Λ) ≤ P * N / R ^ 8 := by
      calc
        _ ≤ (P * R ^ 4) * ((N * R ^ 18) / Λ) :=
          mul_le_mul hlast' (div_le_div_of_nonneg_right hn (by positivity))
            (by positivity) (by positivity)
        _ = P * N / R ^ 8 := by dsimp only [Λ]; field_simp
    have hlarge : J * R ^ 6 + R ^ 2 ≤ (q : ℝ) := by
      calc
        _ ≤ (J + 1) * R ^ 6 := by linarith only [peakPow_mono hR (by norm_num : 2 ≤ 6),
          show (J + 1) * R ^ 6 = J * R ^ 6 + R ^ 6 by ring]
        _ ≤ R ^ 8 := (mul_le_mul_of_nonneg_right hJbig (by positivity)).trans_eq (by ring)
        _ ≤ _ := Nat.le_ceil _
    have hjexp : Real.exp (historyScoreGridOverflowLoss t A - (q : ℝ)) ≤ Real.exp (-(R ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hJcap, hlarge])
    have hbinn (E : ℝ) (hE : E ≤ ((Fintype.card (Path t) : ℝ) + 1) *
        ((Fintype.card A : ℝ) + 1)) : E * Real.exp (-(q : ℝ)) ≤ Real.exp (-(R ^ 2)) := by
      refine (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_log (show 0 < ((Fintype.card (Path t) : ℝ) + 1) *
        ((Fintype.card A : ℝ) + 1) by positivity), ← Real.exp_add]
      exact hjexp
    have hE₁ : (Fintype.card A : ℝ) ≤ ((Fintype.card (Path t) : ℝ) + 1) *
        ((Fintype.card A : ℝ) + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (by positivity)))
    have hE₂ : (Fintype.card (Path t) : ℝ) ≤ ((Fintype.card (Path t) : ℝ) + 1) *
        ((Fintype.card A : ℝ) + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_left (by positivity)))
    have hov : (last + 1 : ℝ) * (n * ((Fintype.card A : ℝ) * Real.exp (-(q : ℝ) * 1) +
        (Fintype.card (Path t) : ℝ) * Real.exp (-(q : ℝ) * 1)) / a) ≤
        2 * P * N * (R ^ 52 * Real.exp (-(1 * R ^ 2))) := by
      simp only [mul_one]
      calc
        _ ≤ (P * R ^ 4) * ((N * R ^ 18) * (Real.exp (-(R ^ 2)) + Real.exp (-(R ^ 2))) / a) := by
          gcongr
          all_goals first | exact hlast' | exact hn | exact hbinn _ hE₁ | exact hbinn _ hE₂
        _ = _ := by rw [one_mul]; dsimp only [a]; field_simp; ring
    have hsum := add_le_add hpu hov
    rw [← mul_add] at hsum
    have hf' : 12 * P ^ 3 * S * (R ^ 82 * Real.exp (-(cD * R ^ 2))) +
        (P * N / R ^ 8 + 2 * P * N * (R ^ 52 * Real.exp (-(1 * R ^ 2)))) < ε := by
      simpa only [Function.comp_def, inv_eq_one_div, mul_one_div, mul_zero, add_zero] using hfailR
    linarith only [hpr, hsum, hf']
  refine hfailbound.trans ((show _ ≤ probabilityOf _ from h).trans (probabilityOf_mono fun z hz m hm => ?_))
  obtain ⟨hW, he⟩ := hz m hm
  refine ⟨hW, he.trans ?_⟩
  have hm' : (m : ℝ) ≤ P * R ^ 4 :=
    (Nat.cast_le.mpr hm).trans ((le_add_of_nonneg_right zero_le_one).trans hlast')
  have hbscale : 1 + 4 * (s₀ + 1 : ℝ) * m ≤ Bc * R ^ 6 := calc
    _ ≤ R ^ 6 + 4 * (S * R ^ 2) * (P * R ^ 4) :=
      add_le_add (one_le_pow₀ hR) (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hm'
        (by positivity) (by positivity))
    _ = _ := by dsimp only [Bc]; ring
  have hlogB : Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) ≤ Real.log Bc + 36 * Real.log R := by
    calc
      _ ≤ Real.log (Bc * R ^ 36) := Real.log_le_log (by positivity)
        ((mul_le_mul_of_nonneg_left hbscale (by positivity : 0 ≤ Λ)).trans_eq
          (by dsimp only [Λ]; ring))
      _ = _ := by rw [Real.log_mul (zero_lt_one.trans_le hBc).ne'
        (pow_ne_zero _ hR₀.ne'), Real.log_pow]; norm_num
  have hlogN : Real.log n ≤ Real.log N + 18 * Real.log R := by
    refine (Real.log_le_log hn₀ hn).trans_eq ?_
    rw [Real.log_mul (zero_lt_one.trans_le hN).ne' (pow_ne_zero _ hR₀.ne'), Real.log_pow]
    norm_num
  have hJbound : 2 * a * historyScoreGridOverflowLoss t A ≤ 2 * J := by
    have h := mul_le_mul_of_nonneg_left hJcap (show 0 ≤ 2 * a by positivity)
    refine h.trans ?_
    dsimp only [a]
    rw [show 2 * (1 / R ^ 30) * (J * R ^ 6) = (2 * J * R ^ 6) / R ^ 30 by ring]
    exact (div_le_iff₀ (show 0 < R ^ 30 by positivity)).mpr
      (mul_le_mul_of_nonneg_left (peakPow_mono hR (by norm_num)) (by positivity))
  have hcapbound : (5 * n * (2 * a + 2 * a) + 2 * a + a) * Real.log (D d R s₀ : ℝ) ≤
      (20 * N + 3) * L := by
    have h := mul_le_mul_of_nonneg_right hn (show 0 ≤ 20 * a by positivity)
    have hpoly : 5 * n * (2 * a + 2 * a) + 2 * a + a ≤ (20 * N * R ^ 18 + 3) / R ^ 30 := by
      calc
        _ = n * (20 * a) + 3 * a := by ring
        _ ≤ (N * R ^ 18) * (20 * a) + 3 * a := add_le_add_left h _
        _ = _ := by dsimp only [a]; ring
    calc
      _ ≤ ((20 * N * R ^ 18 + 3) / R ^ 30) * (L * R ^ 2) :=
        mul_le_mul hpoly hcap (Real.log_nonneg (Nat.one_le_cast.mpr (dim_pos _ _ _))) (by positivity)
      _ = L * ((20 * N * R ^ 20 + 3 * R ^ 2) / R ^ 30) := by ring
      _ ≤ (20 * N + 3) * L := by
        rw [mul_comm (20 * N + 3) L]
        apply mul_le_mul_of_nonneg_left _ hL
        apply (div_le_iff₀ (show 0 < R ^ 30 by positivity)).mpr
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (peakPow_mono hR (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_left (peakPow_mono hR (by norm_num)) (by norm_num))
  have hlogR := Real.log_nonneg hR
  dsimp only [thermalPeakEntropyError]
  change Real.log (Λ * (1 + 4 * (s₀ + 1 : ℝ) * m)) + 3 * Real.log 2 + 3 * Real.log n +
    2 * 1 + 2 * a * historyScoreGridOverflowLoss t A +
      (5 * n * (2 * a + 2 * a) + 2 * a + a) * Real.log (D d R s₀ : ℝ) ≤ C * (1 + Real.log R)
  have hc' : C₀ + 90 * Real.log R ≤ C * (1 + Real.log R) := by
    dsimp only [C]
    nlinarith only [mul_nonneg hC₀ hlogR]
  refine le_trans ?_ hc'
  dsimp only [C₀]
  linarith only [hlogB, hlogN, hJbound, hcapbound]


/-- At every pair of eligible cuts on a common design draw, the normalized
entropy proxy has a vanishing Born error in addition to the two numerical
transport errors. Taking the signed displacement in both directions gives
the two tests with the same state and the same old-column law. -/
theorem thermalPeakEntropy_eventually_neighbor_proxy {d : Mesh} {F : Barrier}
    {M B lo : ℝ} (hM : d.θ ≤ M) (hB : 0 < B) (hlo : 0 < lo) (hlive : lo < d.θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        (t.rounds : ℝ) ≤ B * R ^ 2 → ∀ {last : ℕ}, last ≤ t.slots * t.rounds →
        thermalPrefixDate t last ≤ t.endDate →
        ∀ {A : Type} [Fintype A], Fintype.card A ≤ D d R s₀ → ∀ (τ : Path t)
          (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ),
          Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ)) → (∑ j, p j) = 1 →
          1 - ε ≤ probabilityOf (fun z : Draw t => ∀ cut ≤ last,
            let U := selectedHistoryColumn t z (historyScoreGridPaths t cut τ) cut V
            ∃ hc : 0 < (Uᴴ * U).trace.re, ∀ neighbor ≤ last,
              let W := selectedHistoryColumn t z (historyScoreGridPaths t neighbor τ) neighbor V
              ∃ hn : 0 < (Wᴴ * W).trace.re, ∀ u : ℝ,
                let x := t.flow (thermalPrefixDate t cut)
                let a := 2 * d.rate * x * drift d F x
                let b := production d F x
                let S := thermalPeakRetainedEntropy t cut τ z V hc
                let T := thermalPeakRetainedEntropy t neighbor τ z V hn
                let clip := thermalPeakOldClippedMean t cut p
                |(T - S) / R - (-a * u + clip ((a + b) * u) - clip 0)| ≤
                  ε + |(thermalPeakMeanCapacity t neighbor - thermalPeakMeanCapacity t cut) / R +
                    a * u| + thermalPeakScoreShiftError t cut neighbor ((a + b) * u)) := by
  obtain ⟨C, _, hEntropy⟩ :=
    thermalPeakRetainedEntropy_eventually_allPrefixes (F := F) hM hB hlo hlive
  have hlim : Tendsto (fun R : ℝ => 2 * C * (1 + Real.log R) / R) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.add Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul
      (2 * C)
    have he : (fun R : ℝ => 2 * C * (1 + Real.log R) / R) =
        fun R : ℝ => 2 * C * (R⁻¹ + Real.log R / id R) := by
      funext R
      rw [mul_div_assoc, add_div, one_div]
      rfl
    rw [he]
    simpa only [add_zero, mul_zero] using h
  filter_upwards [eventually_gt_atTop (0 : ℝ), hEntropy ε hε, hlim.eventually (gt_mem_nhds hε)]
    with R hR hEntropyR herror
  intro s₀ t hstart hround last hlast hdate A _ hA τ V p hV hp₁
  refine (hEntropyR t hstart hround hlast hdate hA τ V p hV hp₁).trans
    (probabilityOf_mono fun z hz cut hcut => ?_)
  obtain ⟨hc, hec⟩ := hz cut hcut
  refine ⟨hc, fun neighbor hneighbor => ?_⟩
  obtain ⟨hn, hen⟩ := hz neighbor hneighbor
  refine ⟨hn, fun u => ?_⟩
  dsimp only
  refine (thermalPeakEntropy_neighbor_proxy t hR cut neighbor p (peakOldWeight_nonneg V p hV)
    hp₁ hec hen).trans ?_
  have hle : (C * (1 + Real.log R) + C * (1 + Real.log R)) / R ≤ ε := by
    convert herror.le using 1
    ring
  exact add_le_add_left (add_le_add_left hle _) _

end QG.Scalar.Records
