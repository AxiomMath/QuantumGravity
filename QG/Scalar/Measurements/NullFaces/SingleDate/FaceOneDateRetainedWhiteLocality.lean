import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactRetainedCorrection

/-! The white configuration and its complementary physical Cauchy slots. -/

noncomputable section

open Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped Classical ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open private sliceLabel commutingShift_sliceLabel from QG.Boson.Annulus
open private pair_mixed mixColumns from QG.Scalar.Laboratory.Controls.WorkingCorrection

/-- Combine the odd scalar slot with half the even TT slot, using the
physical convention for a zero white displacement. -/
def oneDateWhiteConfigLabel (z w : Label) : Label :=
  sliceLabel ((1/2 : ℝ) • w.1.1, z.2.2)

/-- The complementary scalar position and TT momentum slots. -/
def oneDateWhiteMomentumLabel (z w : Label) : Label :=
  ((0, w.1.2), ((-2 : ℝ) • z.2.1, 0))

/-- The two white quadratures keep the original support and the
configuration has zero white displacement. -/
theorem oneDate_whiteLabels_supported {O : Set Space3} (z w : Label)
    (hz : pairSupport O z) (hw : pairSupport O w) :
    pairSupport O (oneDateWhiteConfigLabel z w) ∧
      pairSupport O (oneDateWhiteMomentumLabel z w) ∧
      commutingShift (oneDateWhiteConfigLabel z w) = 0 := by
  have hPlus := oneDate_pairSupport_smul hw (1/2)
  have hMinus := oneDate_pairSupport_smul hz (-2)
  refine ⟨⟨⟨?_, hPlus.1.2⟩,⟨hz.2.1,?_⟩⟩,
    ⟨⟨hw.1.1,?_⟩,⟨?_,hMinus.2.2⟩⟩,commutingShift_sliceLabel _⟩
  · change tsupport (0 : Space3 → ℝ) ⊆ O
    simp
  · intro i j
    change tsupport (0 : Space3 → ℝ) ⊆ O
    simp
  · intro i j
    change tsupport (0 : Space3 → ℝ) ⊆ O
    simp
  · change tsupport (0 : Space3 → ℝ) ⊆ O
    simp

private theorem oneDate_whiteConfig_isotropic (z w z' w' : Label) :
    sigma (oneDateWhiteConfigLabel z w) (oneDateWhiteConfigLabel z' w') = 0 := by
  simp [sigma, flat, oneDateWhiteConfigLabel, sliceLabel]

private theorem oneDate_whiteMomentum_isotropic (z w z' w' : Label) :
    sigma (oneDateWhiteMomentumLabel z w) (oneDateWhiteMomentumLabel z' w') = 0 := by
  simp [sigma, flat, oneDateWhiteMomentumLabel]

/-- The compact support criterion gives the physical Weyl membership at
every real parameter on the same fixed mark. -/
theorem oneDate_supported_weyl_inside {c : Constants} {x : Realized c} (w : Field x)
    {R B : ℝ} (hR : R < c.length * B) {z : Label}
    (hz : pairSupport (Metric.closedBall 0 R) z) (t : ℝ) :
    unitaryOp (w.W (t • amplitude c.hbar z)) ∈ BH.inside x B := by
  rw [← amplitude_smul_label, w.extend]
  have hSupp := oneDate_pairSupport_smul hz t
  have hSub : Metric.closedBall (0 : Space3) R ⊆ Metric.ball 0 (c.length * B) :=
    Metric.closedBall_subset_ball hR
  intro U hU
  exact (hU _ (Or.inl ⟨t • z,⟨hSupp.1.1.trans hSub,fun i j => (hSupp.1.2 i j).trans hSub⟩,
    ⟨hSupp.2.1.trans hSub,fun i j => (hSupp.2.2 i j).trans hSub⟩,rfl⟩)).symm

/-- A mixed-Gram inverse on the physical white slots makes a canonical
pair while retaining zero white displacement and compact support. -/
theorem oneDate_whiteLabels_correct {ι : Type} [Fintype ι] {O : Set Space3}
    {ℏ : ℝ} (hℏ : 0 < ℏ) (z w : ι → Label)
    (hz : ∀ i, pairSupport O (z i)) (hw : ∀ i, pairSupport O (w i)) :
    let Z := fun i => oneDateWhiteConfigLabel (z i) (w i)
    let P := fun i => oneDateWhiteMomentumLabel (z i) (w i)
    let q := fun i => amplitude ℏ (Z i)
    let p := fun i => amplitude ℏ (P i)
    ‖workingGram q p - 1‖ ≤ 1/2 →
    ∃ P' : ι → Label,
      (∀ i, pairSupport O (Z i) ∧ commutingShift (Z i) = 0 ∧
        pairSupport O (P' i) ∧ amplitude ℏ (P' i) = correctMomentum q p i) ∧
      Shift q (fun i => amplitude ℏ (P' i)) := by
  intro Z P q p hG
  let G := workingGram q p
  obtain ⟨hDet,_⟩ := compactGram_inverse_bound G hG
  have hLocal (i : ι) : pairSupport O (Z i) ∧ pairSupport O (P i) ∧ commutingShift (Z i) = 0 :=
    oneDate_whiteLabels_supported (z i) (w i) (hz i) (hw i)
  obtain ⟨P',hSupport,hAmp,_⟩ := oneDate_correctMomentum_supported ℏ Z P (fun i => (hLocal i).2.1)
  have hQ (i : ι) : Amplitude (q i) := amplitude_valid hℏ _
  have hP (i : ι) : Amplitude (p i) := amplitude_valid hℏ _
  have hPC (i : ι) : Amplitude (correctMomentum q p i) := correctMomentum_amplitude q p hP i
  have hIm {a b : Label} (h : sigma a b = 0) : (pairAmp (amplitude ℏ a) (amplitude ℏ b)).im = 0 := by
    rw [amplitude_sigma hℏ] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hPim (i j : ι) : (pairAmp (p i) (p j)).im = 0 :=
    hIm (oneDate_whiteMomentum_isotropic (z i) (w i) (z j) (w j))
  have hMixed (f : Amp) (hf : Amplitude f) (j : ι) :
      (pairAmp f (correctMomentum q p j)).im =
        ∑ i, G⁻¹ i j * (pairAmp f (p i)).im := by
    rw [correctMomentum, pair_mixed G⁻¹ p hf hP, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_im]
  have hFlip (f g : Amp) : (pairAmp f g).im = -(pairAmp g f).im := by
    rw [← pair_conj f g, Complex.conj_im, neg_neg]
  refine ⟨P',fun i => ⟨(hLocal i).1,(hLocal i).2.2,hSupport i,hAmp i⟩,?_⟩
  simp only [hAmp]
  refine ⟨fun i => ⟨hQ i,hPC i⟩,fun i j => ⟨?_,?_,?_⟩⟩
  · exact hIm (oneDate_whiteConfig_isotropic (z i) (w i) (z j) (w j))
  · rw [hMixed _ (hPC i)]
    apply Finset.sum_eq_zero
    intro k _
    rw [hFlip (correctMomentum q p i) (p k), hMixed _ (hP k)]
    simp [hPim]
  · have h := congrFun (congrFun (Matrix.mul_nonsing_inv G hDet) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [hMixed _ (hQ i), Finset.mul_sum]
    convert h using 1
    apply Finset.sum_congr rfl
    intro k _
    change 2 * (G⁻¹ k j * (pairAmp (q i) (p k)).im) =
      (2 * (pairAmp (q i) (p k)).im) * G⁻¹ k j
    ring

end QG.Scalar.Laboratory
