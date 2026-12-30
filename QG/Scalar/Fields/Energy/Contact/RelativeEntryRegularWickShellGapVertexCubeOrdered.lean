import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeContact
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapOrdered

/-! Translated and ordered shell rows with the physical distinct-mode columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Oscillator

open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

/-- The three slots of a nine-index coefficient use the three corresponding
blocks of cosine indices in the exact physical cube modes. -/
def wickVertexCubeCoefficientLabels {N : ℕ} (r : Fin 3 → ℤ)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (n : Fin 9 → ℕ) (j : Fin 3) : WickVertexCubeLabel N :=
  ⟨r j, i j, b j, fun a => n (wickVertexCubeAxis (j, a))⟩

/-- The translated count-capped rows use the physical half-open modes and
their actual occupation columns. A normalized coefficient weights the
upward term before its adjoint is added and the two spectral averages
are performed. -/
theorem wickVertexCubeOrdered {N : ℕ} (C : WickVertexCubeFamily N)
    (r : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m cap : ℕ)
    (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1)
    (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (σ : ℝ) (G : (Fin 9 → ℝ) → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hCoeff : ∀ n, ‖relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))) G n‖ ≤
        A * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let label := wickVertexCubeCoefficientLabels r i b
    let e (n : Fin 9 → ℕ) (j : Fin 3) := C.mode (label n j)
    let c := relativeEntry_wickShell_normalizedCoeff
      (wickVertexCubeWidths fun j => (2 : ℝ) ^ r j * (1 / (N : ℝ))) G
    ∃ Mf Mg : ℝ, 0 ≤ Mf ∧ 0 ≤ Mg ∧
      (∀ n k a, ‖e n 0 k a‖ ≤ Mf) ∧ (∀ n k a, ‖e n 2 k a‖ ≤ Mg) ∧
      ∃ B : (Fin 9 → ℕ) → Op H,
        (∀ n, ‖B n‖ ≤ relativeEntry_wickShellSeriesCost m cap Mf Mg) ∧
        (∀ n (u v : H.E), ⟪u, B n v⟫_ℂ =
          (∫ x, ⟪relativeEntry_countAnnihilation S (m+1)
              (relativeEntry_countProbe_memLp (C.amplitude (label n 0)) x) u,
            countMiddleTranslate S hbar (relativeEntry_countMiddle (wickVertexCubeColumns C (label n) S)
              cap (wickVertexCubeSlot (label n) 1) F) x
              (relativeEntry_countAnnihilation S m
                (relativeEntry_countProbe_memLp (C.amplitude (label n 2)) x) v)⟫_ℂ) /
                  ((2 * Real.pi)^3 : ℝ)) ∧
        let row (n : Fin 9 → ℕ) := (((σ : ℂ) * c n) • B n) + (((σ : ℂ) * c n) • B n).adjoint
        let avg (K : Op H) := relativeEntry_countOrderedAverages (S.fock hbar).energy
          ((relativeEntry_countSquareEnergy hbar).spectral S) wE wSq K hψ
        HasSum (fun n => avg (row n)) (avg (∑' n, row n)) ∧
        ‖avg (∑' n, row n)‖ ≤ (∫ t, ‖ψ t‖)^2 *
          (2 * |σ| * A * (Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) *
            ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mg|))) *
            (∑' n : Fin 9 → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  intro label e c
  have hN : 0 < (N : ℝ) := by exact_mod_cast C.positive
  have hSup (j : Fin 3) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n k a, ‖e n j k a‖ ≤ M := by
    obtain ⟨M, hM, hB⟩ := wickVertexCubeMode_uniform (C.patch (i j))
      (by positivity : 0 < (2 : ℝ) ^ r j * (1 / (N : ℝ))) (i j).val (b j)
    exact ⟨M, hM, fun n k a => hB (label n j).cosine k a⟩
  obtain ⟨Mf, hMf, hf⟩ := hSup 0
  obtain ⟨Mg, hMg, hg⟩ := hSup 2
  have hBound (n : Fin 9 → ℕ) := relativeEntry_wickShellSeries_cutBound S hh m cap
    (wickVertexCubeColumns C (label n) S) (wickVertexCubeSlot (label n) 1) F hF
    (C.amplitude (label n 0)) (C.amplitude (label n 2))
    (fun a => ae_of_all _ fun k => hf n k a) (fun a => ae_of_all _ fun k => hg n k a)
  choose B hB hContact using hBound
  exact ⟨Mf, Mg, hMf, hMg, hf, hg, B, hB, hContact,
    relativeEntry_wickShell_signedOrdered_norm (S.fock hbar).energy
      ((relativeEntry_countSquareEnergy hbar).spectral S) wE wSq hψ B Mf Mg hB σ c hA hCoeff⟩

end QG.Scalar.Fields
