import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReflectedRows
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReferenceRow
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRetainedWhiteErrors

/-! Match the actual Gram-corrected momentum and zero-shift rows to the reference projection. -/

noncomputable section

open MeasureTheory InnerProductSpace QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped InnerProductSpace Classical Matrix.Norms.L2Operator
open QG.Scalar.Evaporation.TerminalShiftProjection

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

open private comparison_at_quarter from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalShiftProjection

private theorem projection_same_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S T : Submodule ℝ E) [S.HasOrthogonalProjection]
    [T.HasOrthogonalProjection] (h : S = T) : S.starProjection = T.starProjection := by
  subst T
  rfl

private theorem projection_rescale {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E) {t : ℝ} (ht : t ≠ 0) :
    projection (fun i => t • f i) = projection f := by
  have hSpan : shiftSpan (fun i => t • f i) = shiftSpan f := by
    rw [shiftSpan_eq_span, shiftSpan_eq_span]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · rintro _ ⟨i, rfl⟩
      have hi : t • f i ∈ Submodule.span ℝ (Set.range (fun i => t • f i)) :=
        Submodule.subset_span (Set.mem_range_self i)
      have hs := Submodule.smul_mem _ t⁻¹ hi
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul] at hs
      exact hs
  exact projection_same_submodule _ _ hSpan

/-- The original orthonormal rows, with their given indices, represent the
same projection as the canonical orthonormal basis of the shift span. -/
theorem whiteWickProjection_reference {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E) (hf : Orthonormal ℝ f) :
    projection f = ∑ i, rankOne ℝ (f i) (f i) := by
  let S := Submodule.span ℝ (Set.range f)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let : CompleteSpace S := FiniteDimensional.complete ℝ S
  let : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hProj : projection f = S.starProjection := projection_same_submodule _ _ (shiftSpan_eq_span f)
  rw [hProj]
  let B : Module.Basis ι ℝ S := Module.Basis.span hf.linearIndependent
  have hB (i : ι) : (B i : E) = f i := Module.Basis.coe_span_apply hf.linearIndependent i
  have hO : Orthonormal ℝ B := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(B i : E), (B j : E)⟫_ℝ = _
    rw [hB i, hB j]
    exact (orthonormal_iff_ite.mp hf) i j
  let O := B.toOrthonormalBasis hO
  simpa only [O, Module.Basis.coe_toOrthonormalBasis, hB] using
    O.starProjection_eq_sum_rankOne

private theorem synthesis_norm_orthonormal {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ι → E) (hu : Orthonormal ℝ u) (a : Coefficients ι) :
    ‖synthesis u a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq,
    synthesis_apply, hu.inner_sum _ _ Finset.univ]
  simp only [RCLike.conj_to_real, ← pow_two]

private theorem projection_compared_rescale {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u g : ι → E) (hu : Orthonormal ℝ u)
    {ε : ℝ} (hRows : ∀ i, ‖(1/2 : ℝ) • g i - u i‖ ≤ ε)
    (hSmall : (Fintype.card ι : ℝ) * ε ≤ 1/4) :
    ProjectionDifferenceBound u g (6 * ((Fintype.card ι : ℝ) * ε))
      (6 * ((Fintype.card ι : ℝ) * ε)) := by
  let g₀ (i : ι) := (1/2 : ℝ) • g i
  have hSum : (∑ i, ‖g₀ i - u i‖) ≤ (Fintype.card ι : ℝ) * ε :=
    (Finset.sum_le_sum fun i _ => hRows i).trans_eq (by simp)
  have hSynthesis : ‖synthesis g₀ - synthesis u‖ ≤ (Fintype.card ι : ℝ) * ε := by
    rw [← synthesis_sub]
    exact (synthesis_norm_le_sum _).trans hSum
  have hBase (a : Coefficients ι) : (1/2 : ℝ) * ‖a‖ ≤ ‖synthesis u a‖ := by
    rw [synthesis_norm_orthonormal u hu a]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have h := comparison_at_quarter u g₀ hBase (hSynthesis.trans hSmall)
  unfold ProjectionDifferenceBound at h ⊢
  rw [show projection g₀ = projection g from projection_rescale g (by norm_num)] at h
  obtain ⟨hOp, r, s, a, b, hEq, hCost⟩ := h
  exact ⟨hOp.trans (mul_le_mul_of_nonneg_left hSynthesis (by norm_num)), r, s, a, b, hEq,
    hCost.trans (mul_le_mul_of_nonneg_left hSum (by norm_num))⟩

private theorem collarError_unweighted {f g : Amp} {e : ℝ}
    (h : oneDateCollarError (fun _ => 1) f g e) : ‖ampLp (f - g)‖ ≤ e := by
  have hW (t : Amp) : weightAmp (fun _ => 1) t = t := by
    funext k i
    simp [weightAmp]
  simpa only [hW] using h.2

/-- On the same list, the unchanged zero-shift label supplies the compact
marked factor and the actual Gram-corrected momentum supplies the marked
projection. The factors of two come from the white shift convention. -/
theorem whiteWickMarkedRows_of_corrected {ι : Type*} [Fintype ι] (c : Constants)
    (region : Set Space3) (f : ι → Amp) (hf : ∀ i, Amplitude (f i))
    (hm : ∀ i, realMate (f i) = f i) (Q P : ι → Label)
    (hQ : ∀ i, pairSupport region (Q i) ∧ commutingShift (Q i) = 0)
    {εq εp : ℝ}
    (hConfig : ∀ i, oneDateCollarError (fun _ => 1) (amplitude c.hbar (Q i))
      ((1/2 : ℂ) • undoScalar (f i)) εq)
    (hMom : ∀ i, oneDateCollarError (fun _ => 1) (amplitude c.hbar (P i))
      (Complex.I • undoScalar (f i)) εp) :
    let u := fun i => whiteWickReferenceRow (f i) (hf i) (hm i)
    let g := fun i => shift (amplitude c.hbar (P i))
    Orthonormal ℝ u → (Fintype.card ι : ℝ) * εp ≤ 1/4 →
    ∃ w : ι → realFrameSpace,
      (∀ i, w i ∈ whiteWickCompactRows c region ∧ ‖u i - w i‖ ≤ 2 * εq) ∧
      ProjectionDifferenceBound u g (6 * ((Fintype.card ι : ℝ) * εp))
        (6 * ((Fintype.card ι : ℝ) * εp)) := by
  intro u g hu hSmall
  have hZero (i : ι) : shift (amplitude c.hbar (Q i)) = 0 :=
    shift_zero_of_commuting c.quantum (hQ i).2
  choose v hv using fun i => (shift_config_iff (amplitude_valid c.quantum (Q i))).mp (hZero i)
  let w (i : ι) := (2 : ℝ) • v i
  have hRep (i : ι) : configuration ((1/2 : ℝ) • u i) =ᵐ[volume] (1/2 : ℂ) • undoScalar (f i) := by
    have hS := config_smul (1/2) (u i)
    rw [show ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num] at hS
    exact hS.trans ((undo_congr (whiteWickReferenceRow_rep (hf i) (hm i))).const_smul (1/2 : ℂ))
  refine ⟨w, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (whiteWickCompactRows c region).smul_mem _ (Submodule.subset_span
      ⟨Q i, (hQ i).1.1, (hQ i).1.2, hZero i, hv i⟩)
  · have hDist := config_isometry.dist_eq (v i) ((1/2 : ℝ) • u i)
    rw [dist_eq_norm, dist_eq_norm,
      ampLp_congr (config_valid _) (amplitude_valid c.quantum _) (hv i),
      ampLp_congr (config_valid _) (amplitude_smul _ (undo_valid (hf i))) (hRep i),
      ← ampLp_sub (amplitude_valid c.quantum _) (amplitude_smul _ (undo_valid (hf i)))] at hDist
    have hSmallRow := hDist ▸ collarError_unweighted (hConfig i)
    have hEq : w i - u i = (2 : ℝ) • (v i - (1/2 : ℝ) • u i) := by
      simp only [w, smul_sub, smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]
    rw [norm_sub_rev, hEq]
    exact (norm_smul_le (2 : ℝ) (v i - (1/2 : ℝ) • u i)).trans (by
      rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hSmallRow (by norm_num))
  · refine projection_compared_rescale u g hu (fun i => ?_) hSmall
    let p := Complex.I • undoScalar (f i)
    have hp : Amplitude p := amplitude_smul _ (undo_valid (hf i))
    have hShift : shift p = (2 : ℝ) • u i := whiteWickReferenceRow_shift (hf i) (hm i)
    have hEq : (1/2 : ℝ) • g i - u i = (1/2 : ℝ) • shift (amplitude c.hbar (P i) - p) := by
      rw [shift_sub (amplitude_valid c.quantum _) hp, hShift, smul_sub, smul_smul,
        show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hE := collarError_unweighted (hMom i)
    have hA := amplitude_sub (amplitude_valid c.quantum (P i)) hp
    erw [hEq]
    calc
      _ ≤ ‖(1/2 : ℝ)‖ * ‖shift (amplitude c.hbar (P i) - p)‖ := norm_smul_le _ _
      _ ≤ ‖(1/2 : ℝ)‖ * (2 * normAmp (amplitude c.hbar (P i) - p)) :=
        mul_le_mul_of_nonneg_left (shift_bound hA) (norm_nonneg _)
      _ ≤ _ := by
        rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), ← ampLp_norm hA]
        linarith only [hE]

/-- Use the exact corrected momentum family and unchanged configuration family
from the attained white Gram inverse. These are the input row errors for the
compact cubic, at the bare weight, on its original finite index type. -/
theorem whiteWickCorrectedLabels_bare {ι : Type} [Fintype ι] (c : Constants) (O : Set Space3)
    (z w : ι → Label) (f : ι → Amp) (hz : ∀ i, pairSupport O (z i)) (hw : ∀ i, pairSupport O (w i))
    (hzSlot : ∀ i, (z i).1 = 0) (hwSlot : ∀ i, (w i).2 = 0) (B a d : ℝ) :
    let Q := fun i => oneDateWhiteConfigLabel (z i) (w i)
    let δ := ‖workingGram (fun i => amplitude c.hbar (Q i))
      (fun i => amplitude c.hbar (oneDateWhiteMomentumLabel (z i) (w i))) - 1‖
    δ ≤ 1/2 → 0 ≤ B → 0 ≤ a → 0 ≤ d →
    (∀ i, Amplitude (weightAmp (fun _ => 1) (Complex.I • undoScalar (f i))) ∧
      ‖ampLp (weightAmp (fun _ => 1) (Complex.I • undoScalar (f i)))‖ ≤ B) →
    (∀ i, oneDateCollarError (fun _ => 1) (amplitude c.hbar (z i)) ((-(Complex.I / 2)) • f i) a ∧
      oneDateCollarError (fun _ => 1) (amplitude c.hbar (w i)) (f i) d) →
    ∃ P : ι → Label,
      (∀ i, pairSupport O (Q i) ∧ commutingShift (Q i) = 0 ∧ pairSupport O (P i)) ∧
      Shift (fun i => amplitude c.hbar (Q i)) (fun i => amplitude c.hbar (P i)) ∧
      ∀ i, oneDateCollarError (fun _ => 1) (amplitude c.hbar (Q i))
        ((1/2 : ℂ) • undoScalar (f i)) (a + d/2) ∧
        oneDateCollarError (fun _ => 1) (amplitude c.hbar (P i)) (Complex.I • undoScalar (f i))
          ((d + 2*a) + 2*((Fintype.card ι : ℝ)*(B + (d + 2*a)))*δ) := by
  intro Q δ hδ hB ha hd hRef hRaw
  have h := oneDate_whiteLabels_corrected_weighted c.quantum z w f hz hw hzSlot hwSlot hδ
  obtain ⟨P, hLocal, hShift, hErr⟩ := h
  exact ⟨P, hLocal, hShift, hErr (fun _ => 1) hB ha hd hRef hRaw⟩

end QG.Scalar.Laboratory
