import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingColour

/-! Apply the same scheduled prices to each original kick date. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private cutDyad from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-- The original forward and negative free-flight inputs have the same
price functions and prefix. Each estimate is on its own original Stone
column and is in the inverse-dilated energy graph. -/
theorem rareReturn_scheduledClosing_dates {H : Hilbert} {c : Constants}
    (S : Sectors H) (A : Shear c) (B : WhiteBasis) (D : RareGapCut) (d : ℕ)
    (V : Fin 2 → ℝ → Unitary H H) {r R p : ℝ} {f : Amp}
    (hf : Amplitude f) (hs : ScalarOnly f) (hfSupp : ∀ k, ‖k‖ ∉ Icc r R → f k = 0)
    (T : ℝ) {K₁ K₂ : ℝ → ℝ}
    (hRates : RareReturnScheduledClosingColourBounds S c A B D d V r R (normAmp f) p K₁ K₂) :
    ∀ᶠ L : ℝ in atTop,
      let M := rareReturn_scheduledClosingBoundary d L
      let g (i : Fin 2) := if i = 0 then f else -freeFlight T f
      let X (v : H.E) := V 1 1 (V 0 1 v)
      let Jinv := (S.scaling L).symm
      let P (i : Fin 2) := rareReturn_orderedRaise S 1
        (rareReturn_ordered_physicalOpening S c A.cut D (wickVertexDyadic_colourBlockPrefix d i M))
      let E := (S.fock c.hbar).energy
      1 ≤ L ∧ d ≤ M^2 ∧ L/r ≤ cutDyad D.first (M^2-d) ∧
      (∀ (i : Fin 2) (a : H.E), S.wave 1 a =ᵐ[volume] rareSingleSector (L • dilate L (g i)) →
        (∀ n, n ≠ 1 → S.wave n a =ᵐ[volume] 0) →
        E.graphBound p (Jinv (X a - a - (P 0 a + P 1 a))) (K₁ L/L)) ∧
      (∀ (i : Fin 2) (q : H.E),
        Graph (((A.form (shift (L • dilate L (g i)))).quadraticPart).stoneSpectrum S B).operator S.vac q →
        let b := (((-1/c.hbar : ℝ) : ℂ) * Complex.I) • q
        E.graphBound p (Jinv (X b - b)) (K₂ L/L)) := by
  unfold RareReturnScheduledClosingColourBounds at hRates
  filter_upwards [hRates] with L hL
  obtain ⟨hLarge,hM,hCut,hEstimate⟩ := hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hLarge
  let g (i : Fin 2) := if i = 0 then f else -freeFlight T f
  have hAnn : ∀ᵐ k ∂volume, f k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    ae_of_all _ fun k hk => not_not.mp (fun h => hk (congrFun (hfSupp k h) sc))
  obtain ⟨hf', hs', _⟩ := rareReturn_matchedClosing_signedInput hf hs hAnn T
  have hSupp' (k : Space3) (hk : ‖k‖ ∉ Icc r R) : (-freeFlight T f) k = 0 := by
    funext j
    simp [freeFlight, hfSupp k hk]
  have hInputs (i : Fin 2) : Amplitude (g i) ∧ ScalarOnly (g i) ∧
      normAmp (g i) ≤ normAmp f ∧ (∀ k, ‖k‖ ∉ Icc r R → g i k = 0) := by
    fin_cases i
    · exact ⟨hf, hs, le_rfl, hfSupp⟩
    · exact ⟨hf', hs', (rareReturn_scheduledClosing_signed_norm hf T).le, hSupp'⟩
  refine ⟨hLarge,hM,hCut,?_,?_⟩
  · intro i a ha ha₀
    obtain ⟨hgi,hsi,hNi,hpi⟩ := hInputs i
    obtain ⟨q,hq,_⟩ := rareReturn_exists_bare_opening A S B hL₀ hgi hsi
    have h := (hEstimate hgi hsi hNi hpi ha ha₀ hq (t := 1) (by norm_num)).1
    simpa only [Complex.ofReal_one, one_smul, one_pow, mul_one] using h
  · intro i q hq
    obtain ⟨hgi,hsi,hNi,hpi⟩ := hInputs i
    obtain ⟨a,ha,ha₀⟩ := exists_rareSingleVector S (line_valid (dilate_valid hL₀ hgi) L)
    have h := (hEstimate hgi hsi hNi hpi ha ha₀ hq (t := 1) (by norm_num)).2
    simpa only [abs_one, mul_one] using h

end QG.Scalar.Fields
