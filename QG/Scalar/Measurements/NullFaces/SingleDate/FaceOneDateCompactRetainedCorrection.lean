import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactRetainedFrame

/-! The same inverse corrects the supported labels and every weighted norm. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical.InstalledSupply
open scoped Classical Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open private mixColumns from QG.Scalar.Laboratory.Controls.WorkingCorrection

private def oneDateSupportedLabels (O : Set Space3) : Submodule ℝ Label where
  carrier := {z | pairSupport O z}
  zero_mem' := by simp [pairSupport, SliceSupport]
  add_mem' {z w} hz hw := by
    have addSlice {s t : Slice} (hs : SliceSupport s O) (ht : SliceSupport t O) :
        SliceSupport (s+t) O :=
      ⟨(tsupport_add _ _).trans (union_subset hs.1 ht.1),
        fun i j => (tsupport_add _ _).trans (union_subset (hs.2 i j) (ht.2 i j))⟩
    exact ⟨addSlice hz.1 hw.1,addSlice hz.2 hw.2⟩
  smul_mem' a z hz := by
    have smulSlice {s : Slice} (hs : SliceSupport s O) : SliceSupport (a • s) O :=
      ⟨(tsupport_smul_subset_right (fun _ : Space3 => a) _).trans hs.1,
        fun i j => (tsupport_smul_subset_right (fun _ : Space3 => a) _).trans (hs.2 i j)⟩
    exact ⟨smulSlice hz.1,smulSlice hz.2⟩

/-- Real rescaling keeps a compact Cauchy label in its original support. -/
theorem oneDate_pairSupport_smul {O : Set Space3} {z : Label} (h : pairSupport O z) (t : ℝ) :
    pairSupport O (t • z) :=
  (oneDateSupportedLabels O).smul_mem t h

private def oneDateCauchyAmplitude (ℏ : ℝ) : Label →ₗ[ℝ] Amp where
  toFun := amplitude ℏ
  map_add' := amplitude_add_label ℏ
  map_smul' := amplitude_smul_label ℏ

/-- The momentum columns obtained by the mixed-Gram inverse are still literal
compact Cauchy labels on exactly the original support set. -/
theorem oneDate_correctMomentum_supported {ι : Type} [Fintype ι] {O : Set Space3}
    (ℏ : ℝ) (z w : ι → Label) (hw : ∀ i, pairSupport O (w i)) :
    let q := fun i => amplitude ℏ (z i)
    let p := fun i => amplitude ℏ (w i)
    ∃ w' : ι → Label, (∀ i, pairSupport O (w' i)) ∧
      (∀ i, amplitude ℏ (w' i) = correctMomentum q p i) ∧
      ((∀ i, (w i).2 = 0) → ∀ i, (w' i).2 = 0) := by
  intro q p
  let G := workingGram q p
  let w' : ι → Label := fun j => ∑ i, G⁻¹ i j • w i
  refine ⟨w',fun j => ?_,fun j => ?_,fun h j => ?_⟩
  · exact (oneDateSupportedLabels O).sum_mem fun i _ => (oneDateSupportedLabels O).smul_mem _ (hw i)
  · change oneDateCauchyAmplitude ℏ (∑ i, G⁻¹ i j • w i) = _
    rw [map_sum]
    simp only [map_smul, correctMomentum, mixColumns, oneDateCauchyAmplitude, LinearMap.coe_mk,
      AddHom.coe_mk, G, p]
  · change (∑ i, G⁻¹ i j • w i).2 = 0
    calc
      _ = ∑ i, G⁻¹ i j • (w i).2 :=
        map_sum (LinearMap.snd ℝ Slice Slice) (fun i => G⁻¹ i j • w i) Finset.univ
      _ = 0 := by simp [h]

private theorem oneDate_weighted_error_after_inverse {ι : Type} [Fintype ι]
    (q p f : ι → Amp) (hG : ‖workingGram q p - 1‖ ≤ 1/2) (w : Space3 → ℝ)
    {B E : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hRef : ∀ i, Amplitude (weightAmp w (f i)) ∧ ‖ampLp (weightAmp w (f i))‖ ≤ B)
    (hErr : ∀ i, oneDateCollarError w (p i) (f i) E) :
    ∀ i, oneDateCollarError w (correctMomentum q p i) (f i)
      (E + 2 * ((Fintype.card ι : ℝ) * (B + E)) * ‖workingGram q p - 1‖) := by
  have hp (i : ι) : Amplitude (weightAmp w (p i)) ∧ ‖ampLp (weightAmp w (p i))‖ ≤ B + E := by
    have hAdd : weightAmp w (p i) = weightAmp w (f i) + weightAmp w (p i - f i) := by
      rw [weightAmp_sub]
      abel
    rw [hAdd, ampLp_add (hRef i).1 (hErr i).1]
    exact ⟨amplitude_add (hRef i).1 (hErr i).1,
      (norm_add_le _ _).trans (add_le_add (hRef i).2 (hErr i).2)⟩
  obtain ⟨hValid,hChange⟩ := oneDate_compactGram_weighted_inverse q p hG w
    (fun i => (hp i).1) (add_nonneg hB hE) (fun i => (hp i).2)
  intro i
  rw [oneDateCollarError, weightAmp_sub]
  refine ⟨amplitude_sub (hValid i) (hRef i).1,?_⟩
  rw [ampLp_sub (hValid i) (hRef i).1]
  have hOriginal : ‖ampLp (weightAmp w (p i)) - ampLp (weightAmp w (f i))‖ ≤ E := by
    rw [← ampLp_sub (hp i).1 (hRef i).1, ← weightAmp_sub]
    exact (hErr i).2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ampLp (weightAmp w (p i))) _).trans
    ((add_le_add (hChange i) hOriginal).trans_eq (add_comm _ _))

/-- When the ordinary Gram is half-small, the original odd slot and the
corrected even slot are canonical. The latter stays in the original spatial
support and one inverse controls its error at every allowed weight. -/
theorem oneDate_compactRetained_correct {ι : Type} [Fintype ι] {O : Set Space3}
    {ℏ : ℝ} (hℏ : 0 < ℏ) (z w : ι → Label) (f : ι → Amp)
    (hzSlot : ∀ i, (z i).1 = 0) (hwSlot : ∀ i, (w i).2 = 0)
    (hw : ∀ i, pairSupport O (w i))
    (hG : ‖workingGram (fun i => amplitude ℏ (z i)) (fun i => amplitude ℏ (w i)) - 1‖ ≤ 1/2) :
    let q := fun i => amplitude ℏ (z i)
    let p := fun i => amplitude ℏ (w i)
    let δ := ‖workingGram q p - 1‖
    ∃ w' : ι → Label,
      (∀ i, pairSupport O (w' i) ∧ (w' i).2 = 0 ∧ amplitude ℏ (w' i) = correctMomentum q p i) ∧
      Shift q (correctMomentum q p) ∧ sameSpan q (correctMomentum q p) q p ∧
      ‖(workingGram q p)⁻¹ - 1‖ ≤ 2 * δ ∧
      ∀ (weight : Space3 → ℝ) {B E : ℝ}, 0 ≤ B → 0 ≤ E →
        (∀ i, Amplitude (weightAmp weight (f i)) ∧ ‖ampLp (weightAmp weight (f i))‖ ≤ B) →
        (∀ i, oneDateCollarError weight (p i) (f i) E) →
        ∀ i, oneDateCollarError weight (amplitude ℏ (w' i)) (f i)
          (E + 2 * ((Fintype.card ι : ℝ) * (B + E)) * δ) := by
  intro q p δ
  obtain ⟨w', hSupp, hAmp, hSlot⟩ := oneDate_correctMomentum_supported ℏ z w hw
  have hRealQ (i : ι) : realMate (q i) = (-1 : ℝ) • q i := by
    have h : z i = (0, (z i).2) := Prod.ext (hzSlot i) rfl
    change realMate (amplitude ℏ (z i)) = (-1 : ℝ) • amplitude ℏ (z i)
    rw [h]
    exact oneDate_momentum_amplitude_odd hℏ _
  have hRealP (i : ι) : realMate (p i) = p i := by
    have h : w i = ((w i).1, 0) := Prod.ext rfl (hwSlot i)
    change realMate (amplitude ℏ (w i)) = amplitude ℏ (w i)
    rw [h]
    exact oneDate_position_amplitude_even hℏ _
  obtain ⟨hShift,hSpan,hInv⟩ := compactGram_correctFrame q p
    (fun i => amplitude_valid hℏ (z i)) (fun i => amplitude_valid hℏ (w i)) hRealQ hRealP hG
  refine ⟨w',fun i => ⟨hSupp i,hSlot hwSlot i,hAmp i⟩,hShift,hSpan,hInv,?_⟩
  intro weight B E hB hE hRef hErr i
  rw [hAmp i]
  exact oneDate_weighted_error_after_inverse q p f hG weight hB hE hRef hErr i

end QG.Scalar.Laboratory
