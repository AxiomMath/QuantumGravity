import QG.Scalar.BlackHoles.Records.Histories.SelectedHistoryBounds
import QG.Scalar.BlackHoles.Records.Histories.HistoryPurity
import QG.Scalar.BlackHoles.Records.Histories.HistorySurprisal
import QG.Scalar.BlackHoles.Records.Histories.HistoryInputEntries

/-! The retained rectangular column and its purity budget in a fixed-end surprisal bin. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)
variable {A : Type*}

/-- The single-column contribution on the input level of one old label. -/
def historyScoreAxisDensity (V : Matrix (Fin (D d R s₀)) A ℂ) (a : A) :
    Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ :=
  let v := Matrix.replicateCol Unit (V.col a)
  v * vᴴ

/-- The old axes in a selected bin, with an optional path-dependent mask. -/
def historyScoreMaskedAxes (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A)
    (keep : A → Prop) : Matrix (Fin (D d R s₀)) (↥I) ℂ :=
  Matrix.of fun i a => if keep a.val then V i a.val else 0

/-- The input subdensity for a particular retained prefix. -/
def historyScoreBinInput (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A)
    (keep : A → Prop) : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ :=
  ∑ a : ↥I, (if keep a.val then (1 : ℂ) else 0) • historyScoreAxisDensity V a.val

theorem historyScoreMaskedAxes_body_gram (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A)
    (keep : A → Prop) :
    historyScoreMaskedAxes V I keep * (historyScoreMaskedAxes V I keep)ᴴ =
      historyScoreBinInput V I keep := by
  ext i j
  rw [Matrix.mul_apply, historyScoreBinInput, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : keep a.val <;>
    simp [historyScoreMaskedAxes, historyScoreAxisDensity, Matrix.mul_apply,
      Matrix.conjTranspose_apply, h]

/-- Rows are the body at the declared end; columns retain the history and old-axis labels. -/
def historyScoreBinColumn (z : Draw t) (S : Finset (Path t)) (m e : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A) (keep : Path t → A → Prop) :
    Matrix (Fin (D d R e)) (↥S × ↥I) ℂ :=
  Matrix.of fun i x =>
    if he : prior t x.1.val m = e then
      (historyPrefixAtLevel t z x.1.val m he * historyScoreMaskedAxes V I (keep x.1.val)) i x.2
    else 0

/-- The body Gram is exactly the path-dependent selected matrix appearing in the second moment. -/
theorem historyScoreBinColumn_body_gram (z : Draw t) (S : Finset (Path t)) (m e : ℕ)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A) (keep : Path t → A → Prop) :
    historyScoreBinColumn t z S m e V I keep * (historyScoreBinColumn t z S m e V I keep)ᴴ =
      selectedHistoryMatrix t z S m e fun π => historyScoreBinInput V I (keep π) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, selectedHistoryMatrix, Matrix.sum_apply,
    ← Finset.sum_coe_sort S (fun π => selectedHistoryTerm t z π m e (historyScoreBinInput V I (keep π)) i j)]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases he : prior t π.val m = e
  · let P := historyPrefixAtLevel t z π.val m he
    let B := historyScoreMaskedAxes V I (keep π.val)
    have hgram : (P * B) * (P * B)ᴴ = P * historyScoreBinInput V I (keep π.val) * Pᴴ := by
      rw [Matrix.conjTranspose_mul, ← historyScoreMaskedAxes_body_gram]
      simp only [B, Matrix.mul_assoc]
    have h := congrFun (congrFun hgram i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, historyScoreBinColumn,
      Matrix.of_apply, selectedHistoryTerm, dite_eq_left he, P, B] using h
  · simp [historyScoreBinColumn, selectedHistoryTerm, he]

variable [Fintype A]

private theorem historyScore_eigenvalue_nonneg (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun a => (p a : ℂ))) (a : A) : 0 ≤ p a := by
  have h : 0 ≤ (Vᴴ * V) a a := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg
  simpa only [hV, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp h).1

omit [Fintype A] in
private theorem historyScoreAxisDensity_trace (V : Matrix (Fin (D d R s₀)) A ℂ)
    (p : A → ℝ) (hV : Vᴴ * V = Matrix.diagonal (fun a => (p a : ℂ))) (a : A) :
    (historyScoreAxisDensity V a).trace = (p a : ℂ) := by
  let v := Matrix.replicateCol Unit (V.col a)
  have h : (vᴴ * v) () () = (Vᴴ * V) a a := rfl
  change (v * vᴴ).trace = _
  rw [Matrix.trace_mul_comm, Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, h, hV,
    Matrix.diagonal_apply_eq]

omit [Fintype A] in
private theorem historyScoreAxisDensity_traceNorm (V : Matrix (Fin (D d R s₀)) A ℂ)
    (p : A → ℝ) (hV : Vᴴ * V = Matrix.diagonal (fun a => (p a : ℂ))) (a : A) :
    matrixTraceNorm (historyScoreAxisDensity V a) = p a := by
  have h : (historyScoreAxisDensity V a).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose (Matrix.replicateCol Unit (V.col a))
  rw [matrixTraceNorm_eq_trace_re_of_posSemidef _ h,
    historyScoreAxisDensity_trace V p hV, Complex.ofReal_re]

omit [Fintype A] in
private theorem historyScoreBinInput_frobenius_sq (V : Matrix (Fin (D d R s₀)) A ℂ)
    (p : A → ℝ) (hV : Vᴴ * V = Matrix.diagonal (fun a => (p a : ℂ))) (I : Finset A)
    (keep : A → Prop) :
    ‖historyScoreBinInput V I keep‖ ^ 2 = ∑ a : ↥I, if keep a.val then p a.val ^ 2 else 0 := by
  let B := historyScoreMaskedAxes V I keep
  have he : Bᴴ * B = Matrix.diagonal (fun a : ↥I => if keep a.val then (p a.val : ℂ) else 0) := by
    ext a b
    by_cases hka : keep a.val <;> by_cases hkb : keep b.val
    · have h : (Bᴴ * B) a b = (Vᴴ * V) a.val b.val := by
        simp only [B, historyScoreMaskedAxes, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, ite_eq_left hka, ite_eq_left hkb]
      rw [h, hV, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst b
        simp [hka]
      · have hne : a.val ≠ b.val := fun hv => hab (Subtype.ext hv)
        simp [hab, hne]
    · have hne : a ≠ b := fun h => hkb (h ▸ hka)
      simp [B, historyScoreMaskedAxes, Matrix.mul_apply, Matrix.conjTranspose_apply,
        hne, hka, hkb]
    · simp [B, historyScoreMaskedAxes, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, hka]
    · simp [B, historyScoreMaskedAxes, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, hka, hkb]
  rw [← historyScoreMaskedAxes_body_gram, ← rectangular_gram_frobenius_sq, he,
    Matrix.frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : keep a.val <;> simp [h]

/-- A fixed-end old/path bin has the uncentered purity price with coefficient
one on the diagonal and the actual retained old mass in the additive term. -/
theorem historyScoreBinColumn_secondMoment (hR : 0 < R) {m e : ℕ}
    (hm : m ≤ t.slots * t.rounds) (he : 0 < e) (he₀ : e ≤ s₀)
    (τ : Path t) (S : Finset (Path t))
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun a => (p a : ℂ)))
    (I : Finset A) (keep : Path t → A → Prop) (q b : ℝ)
    (hold : ∀ a ∈ I, p a ≤ Real.exp (-q))
    (hpath : ∀ π ∈ S, pathLaw t π m ≤ Real.exp (-b)) :
    let w := ∑ a ∈ I, p a
    let P := ∑ π ∈ S, pathLaw t π m
    let C (z : Draw t) := historyScoreBinColumn t z S m e V I keep
    realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) ≤
      Real.exp (-(q + b)) * w * P +
        (s₀ + 1 : ℝ) * (4 * w ^ 2 / (D d R e : ℝ)) * m := by
  intro w P C
  let X (a : ↥I) := historyScoreAxisDensity V a.val
  let c (π : Path t) (a : ↥I) : ℂ := if keep π a.val then 1 else 0
  have hc (π : Path t) (a : ↥I) : ‖c π a‖ ≤ 1 := by by_cases h : keep π a.val <;> simp [c, h]
  have hnorm : ∑ a : ↥I, matrixTraceNorm (X a) = w := by
    simp only [X, historyScoreAxisDensity_traceNorm V p hV]
    exact Finset.sum_coe_sort I p
  have hw : 0 ≤ w := Finset.sum_nonneg fun a _ => historyScore_eigenvalue_nonneg V p hV a
  have hinput (π : Path t) : ‖historyScoreBinInput V I (keep π)‖ ^ 2 ≤ Real.exp (-q) * w := by
    rw [historyScoreBinInput_frobenius_sq V p hV, Finset.mul_sum, ← Finset.sum_coe_sort I]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : keep π a.val
    · rw [ite_eq_left h, pow_two]
      exact mul_le_mul_of_nonneg_right (hold a.val a.property) (historyScore_eigenvalue_nonneg V p hV _)
    · simp only [ite_eq_right h]
      exact mul_nonneg (Real.exp_pos _).le (historyScore_eigenvalue_nonneg V p hV _)
  have hdiag : (∑ π ∈ S, if prior t π m = e then
      pathLaw t π m ^ 2 * ‖historyScoreBinInput V I (keep π)‖ ^ 2 else 0) ≤
      Real.exp (-(q + b)) * w * P := by
    change _ ≤ Real.exp (-(q + b)) * w * (∑ π ∈ S, pathLaw t π m)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π hπ => ?_
    have hp := pathLaw_nonneg t hR π m
    have hbound : pathLaw t π m ^ 2 * ‖historyScoreBinInput V I (keep π)‖ ^ 2 ≤
        Real.exp (-(q + b)) * w * pathLaw t π m := by
      calc
        _ ≤ (Real.exp (-b) * pathLaw t π m) * (Real.exp (-q) * w) :=
          mul_le_mul (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hpath π hπ) hp)
            (hinput π) (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le hp)
        _ = _ := by rw [neg_add, Real.exp_add]; ring
    by_cases h : prior t π m = e
    · simpa only [ite_eq_left h] using hbound
    · simp only [ite_eq_right h]
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hw) hp
  have hC : realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) =
      selectedHistorySecondMoment t S m e (fun π => historyScoreBinInput V I (keep π)) := by
    simp only [C, rectangular_gram_frobenius_sq, historyScoreBinColumn_body_gram,
      selectedHistorySecondMoment]
  rw [hC]
  have h := selectedHistorySecondMoment_uncentered t hR (floor := e) he hm S τ hS le_rfl he₀ X c hc
  dsimp only at h
  change selectedHistorySecondMoment t S m e (fun π => historyScoreBinInput V I (keep π)) ≤ _ at h
  rw [hnorm] at h
  exact h.trans (add_le_add_left hdiag _)

omit [Fintype A] in
/-- The real trace of the retained radiation Gram is the actual Born mass of
the selected path-dependent inputs. -/
theorem historyScoreBinColumn_trace (z : Draw t) (S : Finset (Path t)) {m e : ℕ}
    (hend : ∀ π ∈ S, prior t π m = e)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (I : Finset A) (keep : Path t → A → Prop) :
    let C := historyScoreBinColumn t z S m e V I keep
    (Cᴴ * C).trace.re = ∑ π ∈ S, matrixHistoryMass t z π m (historyScoreBinInput V I (keep π)) := by
  dsimp only
  rw [Matrix.trace_mul_comm (historyScoreBinColumn t z S m e V I keep)ᴴ,
    historyScoreBinColumn_body_gram, selectedHistoryMatrix, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  rw [← hend π hπ, selectedHistoryTerm_trace_eq]
  rfl

omit [Fintype A] in
private theorem historyScoreBinInput_trace (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (I : Finset A) :
    (historyScoreBinInput V I (fun _ => True)).trace = ((∑ j ∈ I, p j : ℝ) : ℂ) := by
  simp only [historyScoreBinInput, ite_true, one_smul, Matrix.trace_sum,
    historyScoreAxisDensity_trace V p hV, Complex.ofReal_sum]
  exact Finset.sum_coe_sort I (fun j => (p j : ℂ))

omit [Fintype A] in
/-- With a fixed old mask of positive weight, the error from the product of
the old mass and the numerical path mass is bounded by the discrepancy of
the normalized old input times its old mass. -/
theorem historyScoreBinColumn_weight_error (z : Draw t) {m e : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (S : Finset (Path t))
    (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    (hend : ∀ π ∈ S, prior t π m = e)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (I : Finset A)
    (hw : 0 < ∑ j ∈ I, p j) :
    let w := ∑ j ∈ I, p j
    let X := historyScoreBinInput V I (fun _ => True)
    let ρ := (w⁻¹ : ℝ) • X
    let C := historyScoreBinColumn t z S m e V I (fun _ _ => True)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      |(Cᴴ * C).trace.re - w * ∑ π ∈ S, pathLaw t π m| ≤
        w * matrixHistoryDiscrepancy t z ρ m e := by
  intro w X ρ C
  have hw' : 0 < w := hw
  have hX : X.PosSemidef := by
    dsimp only [X]
    rw [← historyScoreMaskedAxes_body_gram]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  have hρ : ρ.PosSemidef := hX.smul (inv_nonneg.mpr hw'.le)
  have htrace : ρ.trace = 1 := by
    change ((w⁻¹ : ℝ) • X).trace = 1
    rw [Matrix.trace_smul, historyScoreBinInput_trace V p hV, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw'.ne')]
  refine ⟨hρ, htrace, ?_⟩
  have hx : w • ρ = X := by
    change w • (w⁻¹ • X) = _
    rw [smul_smul, mul_inv_cancel₀ hw'.ne', one_smul]
  have hmass (π : Path t) : matrixHistoryMass t z π m X = w * matrixHistoryMass t z π m ρ := by
    rw [← hx]
    simp only [matrixHistoryMass, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hc := historyScoreBinColumn_trace t z S hend V I (fun _ _ => True)
  change (Cᴴ * C).trace.re = ∑ π ∈ S, matrixHistoryMass t z π m X at hc
  simp only [hmass, ← Finset.mul_sum] at hc
  rw [hc, ← mul_sub, abs_mul, abs_of_pos hw']
  exact mul_le_mul_of_nonneg_left
    (historySelection_mass_error t z hm τ S hS (fun π hπ => (hend π hπ).ge) ρ) hw'.le

/-- The half-open surprisal interval on the old eigenvalue labels. -/
def historyScoreOldBin (p : A → ℝ) (a b : ℝ) : Finset A :=
  Finset.univ.filter fun j => 0 < p j ∧ -Real.log (p j) ∈ Set.Ico a b

/-- One representative per prefix in a half-open surprisal interval at a fixed end. -/
def historyScorePathBin (m e : ℕ) (τ : Path t) (a b : ℝ) : Finset (Path t) :=
  (fixedSuffixHistories t m τ).filter fun π =>
    prior t π m = e ∧ 0 < pathLaw t π m ∧ -Real.log (pathLaw t π m) ∈ Set.Ico a b

omit [Fintype A] in
theorem historyScorePathBin_suffix {m e : ℕ} (τ : Path t) (a b : ℝ) :
    ∀ π ∈ historyScorePathBin t m e τ a b, ∀ u : t.Port, m ≤ u.val → π u = τ u :=
  fun _ hπ => (Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2

omit [Fintype A] in
theorem historyScorePathBin_end {m e : ℕ} (τ : Path t) (a b : ℝ) :
    ∀ π ∈ historyScorePathBin t m e τ a b, prior t π m = e :=
  fun _ hπ => (Finset.mem_filter.mp hπ).2.1

private theorem historyScoreOldBin_bounds (p : A → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h₁ : ∑ j, p j = 1) (a b : ℝ) :
    ((historyScoreOldBin p a b).card : ℝ) ≤ Real.exp b ∧
      ∀ j ∈ historyScoreOldBin p a b, p j ≤ Real.exp (-a) := by
  let I := historyScoreOldBin p a b
  have hi (j : A) (hj : j ∈ I) : 0 < p j ∧ -Real.log (p j) ∈ Set.Ico a b :=
    (Finset.mem_filter.mp hj).2
  have hlo (j : A) (hj : j ∈ I) : Real.exp (-b) ≤ p j := by
    obtain ⟨hpos, hw⟩ := hi j hj
    rw [← Real.exp_log hpos, Real.exp_le_exp]
    linarith [hw.2]
  constructor
  · have hc : (I.card : ℝ) * Real.exp (-b) ≤ 1 := by
      calc
        _ = ∑ _j ∈ I, Real.exp (-b) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I, p j := Finset.sum_le_sum hlo
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun j _ _ => hp j)).trans_eq h₁
    apply (le_div_iff₀ (Real.exp_pos _)).mpr at hc
    rwa [Real.exp_neg, one_div, inv_inv] at hc
  · intro j hj
    obtain ⟨hpos, hw⟩ := hi j hj
    rw [← Real.exp_log hpos, Real.exp_le_exp]
    linarith [hw.1]

omit [Fintype A] in
private theorem historyScorePathBin_bounds (hR : 0 < R) {m e : ℕ}
    (hm : m ≤ t.slots * t.rounds) (τ : Path t) (a b : ℝ) :
    ((historyScorePathBin t m e τ a b).card : ℝ) ≤ Real.exp b ∧
      ∀ π ∈ historyScorePathBin t m e τ a b, pathLaw t π m ≤ Real.exp (-a) := by
  apply historySurprisal_window_bounds t hR _ hm τ (historyScorePathBin_suffix t τ a b)
  intro π hπ
  obtain ⟨hpos, hw⟩ := (Finset.mem_filter.mp hπ).2.2
  exact ⟨hpos, hw.1, hw.2.le⟩

/-- For two actual surprisal bins at a positive end, the diagonal contribution
is at most `exp (-(q₀+b₀))`. The column dimension is at most `exp (q₁+b₁)`. -/
theorem historyScoreSurprisalBin_bounds (hR : 0 < R) {m e : ℕ}
    (hm : m ≤ t.slots * t.rounds) (he : 0 < e) (he₀ : e ≤ s₀) (τ : Path t)
    (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ)
    (hV : Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ))) (h₁ : ∑ j, p j = 1)
    (q₀ q₁ b₀ b₁ : ℝ) :
    let I := historyScoreOldBin p q₀ q₁
    let S := historyScorePathBin t m e τ b₀ b₁
    let C (z : Draw t) := historyScoreBinColumn t z S m e V I (fun _ _ => True)
    (realAverage (fun z => ‖(C z)ᴴ * C z‖ ^ 2) ≤
      Real.exp (-(q₀ + b₀)) + (s₀ + 1 : ℝ) * (4 / (D d R e : ℝ)) * m) ∧
    (Fintype.card (↥S × ↥I) : ℝ) ≤ Real.exp (q₁ + b₁) := by
  intro I S C
  let w := ∑ j ∈ I, p j
  let P := ∑ π ∈ S, pathLaw t π m
  have hp := historyScore_eigenvalue_nonneg V p hV
  have hS := historyScorePathBin_suffix t (m := m) (e := e) τ b₀ b₁
  obtain ⟨hcardI, hI⟩ := historyScoreOldBin_bounds p hp h₁ q₀ q₁
  obtain ⟨hcardS, hP⟩ := historyScorePathBin_bounds t hR (e := e) hm τ b₀ b₁
  have hw₀ : 0 ≤ w := Finset.sum_nonneg fun j _ => hp j
  have hw₁ : w ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun j _ _ => hp j)).trans_eq h₁
  have hP₀ : 0 ≤ P := Finset.sum_nonneg fun π _ => pathLaw_nonneg t hR π m
  have hP₁ : P ≤ 1 := by
    have h := history_sum_le_normalized_of_fixed_suffix t S hm τ hS
      (fun π => pathLaw t π m) (fun π => pathLaw_nonneg t hR π m)
      (fun _ _ hpref => pathLaw_prefix_congr t hpref)
    rwa [pathLaw_sum t hR hm, div_self (by unfold continuationCount; positivity)] at h
  constructor
  · refine (historyScoreBinColumn_secondMoment t hR hm he he₀ τ S hS V p hV I
        (fun _ _ => True) q₀ b₀ hI hP).trans ?_
    change Real.exp (-(q₀ + b₀)) * w * P + _ ≤ _
    apply add_le_add
    · calc
        _ ≤ Real.exp (-(q₀ + b₀)) * 1 * 1 := by gcongr
        _ = _ := by simp
    · have hD : 0 < (D d R e : ℝ) := by exact_mod_cast dim_pos d R e
      have hs : w ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - w)]
      gcongr
      change 4 * w ^ 2 ≤ (4 : ℝ)
      linarith only [hs]
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add, Fintype.card_coe, Fintype.card_coe, mul_comm]
    exact mul_le_mul hcardI hcardS (Nat.cast_nonneg _) (Real.exp_pos _).le

end QG.Scalar.Records
