import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRetainedWhiteLocality

/-! Weighted errors for the same scalar and TT cuts in the white-slot convention. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open private transform_zero sliceLabel from QG.Boson.Annulus
open private integral_fibreNormSq from QG.Boson.Motion.Continuity
open private oneDate_weighted_error_after_inverse from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactRetainedCorrection

private def scalarTensorSplice (s t : Amp) : Amp := fun k i =>
  if i = sc then s k i else t k i

private theorem scalarTensorSplice_valid {s t : Amp} (hs : Amplitude s) (ht : Amplitude t) :
    Amplitude (scalarTensorSplice s t) := by
  refine ⟨fun i => ?_,?_⟩
  · by_cases hi : i = sc
    · simpa only [scalarTensorSplice, hi, ite_true] using hs.1 i
    · simpa only [scalarTensorSplice, hi, ite_false] using ht.1 i
  · filter_upwards [ht.2] with k hk
    simpa [scalarTensorSplice, Screen, tt, sc] using hk

private theorem scalarTensorSplice_norm {s t : Amp} (hs : Amplitude s) (ht : Amplitude t) :
    ‖ampLp (scalarTensorSplice s t)‖ ≤ ‖ampLp s‖ + ‖ampLp t‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← integral_fibreNormSq (scalarTensorSplice_valid hs ht)]
  calc
    _ ≤ ∫ k, fibreNormSq (s k) + fibreNormSq (t k) := by
      apply integral_mono (integrable_fibreNormSq (scalarTensorSplice_valid hs ht))
        ((integrable_fibreNormSq hs).add (integrable_fibreNormSq ht))
      intro k
      simp only [Pi.add_apply, fibreNormSq, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = sc
      · simp [scalarTensorSplice, h]
      · simp [scalarTensorSplice, h]
    _ = ‖ampLp s‖^2 + ‖ampLp t‖^2 := by
      rw [integral_add (integrable_fibreNormSq hs) (integrable_fibreNormSq ht),
        integral_fibreNormSq hs, integral_fibreNormSq ht]
    _ ≤ _ := by
      nlinarith [mul_nonneg (norm_nonneg (ampLp s)) (norm_nonneg (ampLp t))]

private theorem configAmp_splice {ℏ : ℝ} {z w : Label} (hz : z.1 = 0) (hw : w.2 = 0) :
    amplitude ℏ (oneDateWhiteConfigLabel z w) =
      scalarTensorSplice (amplitude ℏ z) ((1/2 : ℂ) • amplitude ℏ w) := by
  funext k i
  rcases i with ⟨i,j⟩ | u
  · have ht : fourierSlice ((1/2 : ℝ) • w.1) k (tt i j) =
        (1/2 : ℂ) * fourierSlice w.1 k (tt i j) := by
      rw [fourierSlice_smul]
      norm_num [Complex.real_smul]
    change (‖k‖ * fourierSlice ((1/2 : ℝ) • w.1) k (tt i j) +
        Complex.I * transform (0 : Test) k) / _ = _
    rw [ht, transform_zero]
    have hzero : transform (0 : Space3 → ℝ) k = 0 := transform_zero k
    simp [scalarTensorSplice, tt, sc, amplitude, fourierSlice, hw, hzero]
    ring
  · cases u
    change ((‖k‖ : ℂ) * transform (0 : Test) k + Complex.I * transform z.2.2 k) / _ = _
    simp [scalarTensorSplice, sc, amplitude, fourierSlice, hz]

private theorem momentumAmp_splice {ℏ : ℝ} {z w : Label} (hz : z.1 = 0) (hw : w.2 = 0) :
    amplitude ℏ (oneDateWhiteMomentumLabel z w) =
      scalarTensorSplice (amplitude ℏ w) ((-2 : ℂ) • amplitude ℏ z) := by
  funext k i
  rcases i with ⟨i,j⟩ | u
  · have ht : fourierSlice ((-2 : ℝ) • z.2) k (tt i j) =
        (-2 : ℂ) * fourierSlice z.2 k (tt i j) := by
      rw [fourierSlice_smul]
      norm_num [Complex.real_smul]
    change ((‖k‖ : ℂ) * transform (0 : Test) k + Complex.I *
      fourierSlice ((-2 : ℝ) • z.2) k (tt i j)) / _ = _
    rw [ht, transform_zero]
    have hzero : transform (0 : Space3 → ℝ) k = 0 := transform_zero k
    simp [scalarTensorSplice, tt, sc, amplitude, fourierSlice, hz, hzero]
    ring
  · cases u
    change ((‖k‖ : ℂ) * transform w.1.2 k + Complex.I * transform (0 : Test) k) / _ = _
    simp [scalarTensorSplice, sc, amplitude, fourierSlice, hw]

private theorem configRef_splice (f : Amp) :
    (1/2 : ℂ) • undoScalar f = scalarTensorSplice ((-(Complex.I / 2)) • f) ((1/2 : ℂ) • f) := by
  funext k i
  by_cases h : i = sc
  · simp [undoScalar, scalarTensorSplice, h]
    ring
  · simp [undoScalar, scalarTensorSplice, h]

private theorem momentumRef_splice (f : Amp) :
    Complex.I • undoScalar f =
      scalarTensorSplice f ((-2 : ℂ) • ((-(Complex.I / 2)) • f)) := by
  funext k i
  by_cases h : i = sc
  · simp [undoScalar, scalarTensorSplice, h, ← mul_assoc]
  · simp [undoScalar, scalarTensorSplice, h]
    ring

private theorem splice_weighted_error (w : Space3 → ℝ) {a b s t : Amp} (c : ℂ) {A B : ℝ}
    (ha : oneDateCollarError w a s A) (hb : oneDateCollarError w b t B) :
    oneDateCollarError w (scalarTensorSplice a (c • b)) (scalarTensorSplice s (c • t))
      (A + ‖c‖ * B) := by
  have hEq : weightAmp w (scalarTensorSplice a (c • b) - scalarTensorSplice s (c • t)) =
      scalarTensorSplice (weightAmp w (a - s)) (c • weightAmp w (b - t)) := by
    funext k i
    by_cases h : i = sc
    · simp [weightAmp, scalarTensorSplice, h]
    · simp [weightAmp, scalarTensorSplice, h]
      ring
  rw [oneDateCollarError, hEq]
  refine ⟨scalarTensorSplice_valid ha.1 (amplitude_smul c hb.1),?_⟩
  refine (scalarTensorSplice_norm ha.1 (amplitude_smul c hb.1)).trans ?_
  rw [ampLp_smul c hb.1, norm_smul]
  exact add_le_add ha.2 (mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _))

/-- The physical zero-white-shift convention uses the same cut data and
has simultaneous weighted errors against the corresponding rotated modes. -/
theorem oneDate_whiteLabels_weighted_errors {ℏ : ℝ} {z w : Label}
    (hz : z.1 = 0) (hw : w.2 = 0) (f : Amp) (weight : Space3 → ℝ) {εq εp : ℝ}
    (hq : oneDateCollarError weight (amplitude ℏ z) ((-(Complex.I / 2)) • f) εq)
    (hp : oneDateCollarError weight (amplitude ℏ w) f εp) :
    oneDateCollarError weight (amplitude ℏ (oneDateWhiteConfigLabel z w))
      ((1/2 : ℂ) • undoScalar f) (εq + εp/2) ∧
    oneDateCollarError weight (amplitude ℏ (oneDateWhiteMomentumLabel z w))
      (Complex.I • undoScalar f) (εp + 2*εq) := by
  constructor
  · rw [configAmp_splice hz hw, configRef_splice]
    have h := splice_weighted_error weight (1/2 : ℂ) hq hp
    have hn : ‖(1/2 : ℂ)‖ = 1/2 := by rw [norm_div, norm_one]; norm_num
    rw [hn] at h
    rw [show εp / 2 = (1/2 : ℝ) * εp by ring]
    exact h
  · rw [momentumAmp_splice hz hw, momentumRef_splice]
    simpa using splice_weighted_error weight (-2 : ℂ) hp hq

/-- The reference white quadratures have the same identity mixed Gram
as the unrotated orthonormal retained modes. -/
theorem oneDate_whiteLabels_gram_bound {ι : Type} [Fintype ι] {ℏ : ℝ} (hℏ : 0 < ℏ)
    (z w : ι → Label) (f : ι → Amp) (hz : ∀ i, (z i).1 = 0) (hw : ∀ i, (w i).2 = 0)
    (hf : ∀ i, Amplitude (f i) ∧ ‖ampLp (f i)‖ = 1)
    (hGram : workingGram (fun i => (-(Complex.I / 2)) • f i) f = 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hError : ∀ i, oneDateCollarError (fun _ => 1) (amplitude ℏ (z i)) ((-(Complex.I / 2)) • f i) E ∧
      oneDateCollarError (fun _ => 1) (amplitude ℏ (w i)) (f i) (2*E)) :
    let q := fun i => amplitude ℏ (oneDateWhiteConfigLabel (z i) (w i))
    let p := fun i => amplitude ℏ (oneDateWhiteMomentumLabel (z i) (w i))
    ‖workingGram q p - 1‖ ≤ (Fintype.card ι : ℝ)^2 * (4*E * (1 + 4*E) + 4*E) := by
  intro q p
  let q₀ := fun i => (1/2 : ℂ) • undoScalar (f i)
  let p₀ := fun i => Complex.I • undoScalar (f i)
  have hUnit (i : ι) : ‖ampLp (undoScalar (f i))‖ = 1 := by
    rw [ampLp_norm (undo_valid (hf i).1), normAmp, undo_pair, ← normAmp, ← ampLp_norm (hf i).1]
    exact (hf i).2
  have hCanon : workingGram q₀ p₀ = 1 := by
    rw [← hGram]
    ext i j
    have hQ : q₀ i = Complex.I • undoScalar ((-(Complex.I / 2)) • f i) := by
      simp only [q₀, undo_smul, smul_smul, mul_neg, ← mul_div_assoc, Complex.I_mul_I]
      norm_num
    rw [workingGram, workingGram, hQ]
    change 2 * (pairAmp (Complex.I • undoScalar ((-(Complex.I / 2)) • f i))
      (Complex.I • undoScalar (f j))).im = _
    rw [pair_smul_left, pair_smul_right, Complex.conj_I, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, undo_pair]
  have hErr (i : ι) :
      oneDateCollarError (fun _ => 1) (q i) (q₀ i) (2*E) ∧
        oneDateCollarError (fun _ => 1) (p i) (p₀ i) (4*E) := by
    have h := oneDate_whiteLabels_weighted_errors (hz i) (hw i) (f i) (fun _ => 1)
      (hError i).1 (hError i).2
    rwa [show E + 2*E/2 = 2*E by ring, show 2*E + 2*E = 4*E by ring] at h
  have hWeight (x : Amp) : weightAmp (fun _ => 1) x = x := by
    funext k i
    simp [weightAmp]
  have h := oneDate_compactGram_bound_of_pair_columns q p q₀ p₀
    (fun i => amplitude_valid hℏ _) (fun i => amplitude_valid hℏ _)
    (fun i => amplitude_smul _ (undo_valid (hf i).1))
    (fun i => amplitude_smul _ (undo_valid (hf i).1)) hCanon
    (fun i => by
      change ‖ampLp ((1/2 : ℂ) • undoScalar (f i))‖ ≤ 1/2
      rw [ampLp_smul _ (undo_valid (hf i).1), norm_smul, hUnit i, mul_one, norm_div, norm_one]
      norm_num)
    (fun i => by
      change ‖ampLp (Complex.I • undoScalar (f i))‖ ≤ 1
      rw [ampLp_smul _ (undo_valid (hf i).1), norm_smul, hUnit i, mul_one, Complex.norm_I])
    (show 0 ≤ 2*E by positivity) (show 0 ≤ 4*E by positivity)
    (fun i => by simpa only [hWeight] using (hErr i).1.2)
    (fun i => by simpa only [hWeight] using (hErr i).2.2)
  exact h.trans_eq (by ring)

/-- The exact white Gram inverse uses one supported momentum family in
all weighted norms. The same estimates also control the zero-shift family,
whose labels are unchanged by the inverse. -/
theorem oneDate_whiteLabels_corrected_weighted {ι : Type} [Fintype ι] {O : Set Space3}
    {ℏ : ℝ} (hℏ : 0 < ℏ) (z w : ι → Label) (f : ι → Amp)
    (hz : ∀ i, pairSupport O (z i)) (hw : ∀ i, pairSupport O (w i))
    (hzSlot : ∀ i, (z i).1 = 0) (hwSlot : ∀ i, (w i).2 = 0) :
    let Z := fun i => oneDateWhiteConfigLabel (z i) (w i)
    let q := fun i => amplitude ℏ (Z i)
    let p := fun i => amplitude ℏ (oneDateWhiteMomentumLabel (z i) (w i))
    let δ := ‖workingGram q p - 1‖
    δ ≤ 1/2 →
    ∃ P' : ι → Label,
      (∀ i, pairSupport O (Z i) ∧ commutingShift (Z i) = 0 ∧ pairSupport O (P' i)) ∧
      Shift q (fun i => amplitude ℏ (P' i)) ∧
      ∀ (weight : Space3 → ℝ) {B εq εp : ℝ}, 0 ≤ B → 0 ≤ εq → 0 ≤ εp →
        (∀ i, Amplitude (weightAmp weight (Complex.I • undoScalar (f i))) ∧
          ‖ampLp (weightAmp weight (Complex.I • undoScalar (f i)))‖ ≤ B) →
        (∀ i, oneDateCollarError weight (amplitude ℏ (z i)) ((-(Complex.I / 2)) • f i) εq ∧
          oneDateCollarError weight (amplitude ℏ (w i)) (f i) εp) →
        ∀ i, oneDateCollarError weight (q i) ((1/2 : ℂ) • undoScalar (f i)) (εq + εp/2) ∧
          oneDateCollarError weight (amplitude ℏ (P' i)) (Complex.I • undoScalar (f i))
            ((εp + 2*εq) + 2*((Fintype.card ι : ℝ)*(B + (εp + 2*εq)))*δ) := by
  intro Z q p δ hG
  obtain ⟨P',hLocal,hShift⟩ := oneDate_whiteLabels_correct hℏ z w hz hw hG
  refine ⟨P',fun i => ⟨(hLocal i).1,(hLocal i).2.1,(hLocal i).2.2.1⟩,hShift,?_⟩
  intro weight B εq εp hB hεq hεp hRef hRaw i
  have hErr (j : ι) :=
    oneDate_whiteLabels_weighted_errors (hzSlot j) (hwSlot j) (f j) weight (hRaw j).1 (hRaw j).2
  refine ⟨(hErr i).1,?_⟩
  rw [(hLocal i).2.2.2]
  exact oneDate_weighted_error_after_inverse q p (fun j => Complex.I • undoScalar (f j)) hG
    weight hB (by positivity) hRef (fun j => (hErr j).2) i

end QG.Scalar.Laboratory
