import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Raw cutoff differences on the common active-count event before averaging. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

private theorem wickVertexDyadic_rowOperator {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) :
    ∃ B : Op H, ∀ u v, ⟪u, B v⟫_ℂ = wickVertexCubeTranslatedForm C l S ħ m cap F u v := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hSup (j : Fin 3) : ∃ M : ℝ, ∀ a, ∀ᵐ k ∂volume, ‖C.mode (l j) k a‖ ≤ M := by
    let b := l j
    obtain ⟨M, _, hM⟩ := wickVertexCubeMode_uniform (C.patch b.cell)
      (by positivity : 0 < (2 : ℝ)^b.ring * (1 / (N : ℝ))) b.cell.val b.spin
    exact ⟨M, fun a => ae_of_all _ fun k => hM b.cosine k a⟩
  obtain ⟨Mf, hMf⟩ := hSup 0
  obtain ⟨Mg, hMg⟩ := hSup 2
  obtain ⟨B, _, hB⟩ := relativeEntry_wickShellSeries_cutBound S hħ m cap
    (wickVertexCubeColumns C l S) (wickVertexCubeSlot l 1) F hF
    (C.amplitude (l 0)) (C.amplitude (l 2)) hMf hMg
  exact ⟨B, hB⟩

private theorem wickVertexDyadic_translation_raiseCap {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (m cap cap' : ℕ) (hCap : cap ≤ cap') (F : ℕ → ℝ) (hF : ∀ a, cap < a → F a = 0)
    (u v : H.E) :
    wickVertexCubeTranslatedForm C l S ħ m cap F u v =
      wickVertexCubeTranslatedForm C l S ħ m cap' F u v := by
  unfold wickVertexCubeTranslatedForm
  rw [relativeEntry_wickOccupation_profile_cap _ _ hCap hF]

/-- Two supported profiles agree on the right and on the left of the
sharp active-band event whenever their low-count values agree. This is
the upward translated row, prior to forming the signed operator. -/
theorem wickVertexDyadic_rawRow_lowBand {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {ħ : ℝ} (hħ : ħ ≠ 0) (m cap refCap : ℕ)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val ⊆ ann)
    (F G : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hG : ∀ a, |G a| ≤ 1)
    (hCap : ∀ a, cap < a → F a = 0) (hRef : ∀ a, refCap < a → G a = 0)
    {threshold : ℝ} (hEqual : ∀ a : ℕ, (a : ℝ) < threshold → F a = G a) :
    let P := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    ∀ u v : H.E,
      wickVertexCubeTranslatedForm C l S ħ m cap F u (P v) =
        wickVertexCubeTranslatedForm C l S ħ m refCap G u (P v) ∧
      wickVertexCubeTranslatedForm C l S ħ m cap F (P u) v =
        wickVertexCubeTranslatedForm C l S ħ m refCap G (P u) v := by
  intro P u v
  let b := max cap refCap
  let e := wickVertexCubeModes C l
  have he (i : Fin (wickVertexCubeDimension l)) : Amplitude (e i) := C.amplitude _
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∉ ann → C.mode (l j) k = 0 :=
    ae_of_all _ fun k hk => wickVertexCubeMode_zero_off C (l j) (fun h => hk (hAnn j h))
  have heAnn (i : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, k ∉ ann → e i k = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l i
    simpa only [e, wickVertexCubeModes_slot] using hMode j
  have hOp (J : ℕ → ℝ) (hJ : ∀ a, |J a| ≤ 1) :
      ∃ B : Op H, ∀ x y, ⟪x, B y⟫_ℂ = wickVertexCubeTranslatedForm C l S ħ m b J x y :=
    wickVertexDyadic_rowOperator C l S hħ m b J hJ
  choose B hB using hOp
  let D (J : ℕ → ℝ) : Op H := if hJ : ∀ a, |J a| ≤ 1 then B J hJ else 0
  have hD (J : ℕ → ℝ) (hJ : ∀ a, |J a| ≤ 1) (x y : H.E) :
      ⟪x, D J y⟫_ℂ = wickVertexCubeTranslatedForm C l S ħ m b J x y := by
    unfold D
    rw [dite_eq_left hJ]
    exact hB J hJ x y
  let κ : ℂ := ((2 * Real.pi)^3 : ℝ)
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < (2 * Real.pi)^3 by positivity).ne'
  have hMatrix (J : ℕ → ℝ) (hJ : J ∈ ({F,G} : Set (ℕ → ℝ))) (x y : H.E) :
      ⟪x, (κ • D J) y⟫_ℂ = ∫ a,
        ⟪relativeEntry_countAnnihilation S (m+1) (relativeEntry_countProbe_memLp (C.amplitude (l 0)) a) x,
          countMiddleTranslate S ħ (relativeEntry_countMiddle (wickVertexCubeColumns C l S) b
            (wickVertexCubeSlot l 1) J) a
            (relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp (C.amplitude (l 2)) a) y)⟫_ℂ := by
    have hJ' : ∀ a, |J a| ≤ 1 := by
      rcases hJ with h | h
      · exact (show J = F from h).symm ▸ hF
      · exact (Set.mem_singleton_iff.mp h).symm ▸ hG
    rw [smul_apply, inner_smul_right, hD J hJ' x y]
    unfold wickVertexCubeTranslatedForm
    change κ * (_ / κ) = _
    rw [mul_div_cancel₀ _ hκ]
  have hLow := relativeEntry_countPhysical_sub_lowBand S hħ ha (wickVertexCubeColumns C l S)
    (relativeEntry_wickOccupation_band_support S e he (wickVertexCubeModes_pair C l) ha heAnn)
    b (wickVertexCubeSlot l 1) hEqual (m+1) m (C.amplitude (l 0)) (C.amplitude (l 2))
    (hMode 0) (hMode 2) (fun J => κ • D J) hMatrix
  change (κ • D F - κ • D G).comp P = 0 ∧ P.comp (κ • D F - κ • D G) = 0 at hLow
  rw [← smul_sub, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] at hLow
  have hR := (smul_eq_zero.mp hLow.1).resolve_left hκ
  have hL := (smul_eq_zero.mp hLow.2).resolve_left hκ
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, sub_eq_zero] at hR hL
  have hSelf : P.adjoint = P := ((relativeEntry_countBandNumber ann ha).spectral S).symm _ measurableSet_Iio
  have hRight : ⟪u, D F (P v)⟫_ℂ = ⟪u, D G (P v)⟫_ℂ :=
    congrArg (fun w => ⟪u,w⟫_ℂ) (DFunLike.congr_fun hR v)
  have hLeft : ⟪P u, D F v⟫_ℂ = ⟪P u, D G v⟫_ℂ := by
    rw [← hSelf, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun w => ⟪u,w⟫_ℂ) (DFunLike.congr_fun hL v)
  rw [hD F hF, hD G hG] at hRight hLeft
  simp only [wickVertexDyadic_translation_raiseCap C l S ħ m cap b (le_max_left _ _) F hCap,
    wickVertexDyadic_translation_raiseCap C l S ħ m refCap b (le_max_right _ _) G hRef]
  exact ⟨hRight, hLeft⟩

end QG.Scalar.Fields
