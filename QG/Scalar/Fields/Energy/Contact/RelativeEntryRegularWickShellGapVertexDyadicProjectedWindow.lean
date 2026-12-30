import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedEvents
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Apply the physical spatial projection to the actual clipped Wick contact. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

/-- The physical projected and ordered shell on the original clipped
Fock space has the same window price and both spectral transfer widths. -/
theorem wickVertexDyadic_projectedWindowOperator {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {s ℓ : ℝ}, 0 < s → 1 ≤ ℓ →
    ∀ (I : Finset (WickVertexShellCell N)),
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) →
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) →
    ∀ {H : Hilbert} (S : Sectors H) {D : ℝ}, 0 ≤ D →
    ∀ (cap : ℕ) (F : ℕ → ℝ), (∀ a, |F a| ≤ 1) → (∀ a, cap < a → F a = 0) →
    ∀ {wE wSq : ℝ}, 2 * c.hbar / s ≤ wE → 2 * c.hbar^2 / s^2 ≤ wSq →
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let L := K * ℓ^121 * Real.sqrt ((cap : ℝ)+1) * D
    ∃ U : Op H, ‖U‖ ≤ L ∧
      (∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v) ∧
      let M := wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)
      ‖M‖ ≤ (∫ t, ‖wickVertexPlateauWindow t‖)^2 * (2 * L) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*wE ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*wSq ≤ |x-y|) → (Sq.P p).comp (M.comp (Sq.P q)) = 0) := by
  obtain ⟨K, hK, hWindow⟩ := wickVertexDyadic_windowOperator C c R hρ hρ₀ hρ₁
  refine ⟨K, hK, ?_⟩
  intro s ℓ hs hℓ I hI hCover H S D hD cap F hF hCap wE wSq hE hSq E Sq L
  obtain ⟨U, hU, hForm, hSigned, _⟩ := hWindow hs hℓ I hI hCover S hD cap F hF hCap hE hSq
  refine ⟨U, hU, hForm, ?_⟩
  have hE' : 0 < wE := (div_pos (by linarith [c.quantum]) hs).trans_le hE
  have hSq' : 0 < wSq :=
    (div_pos (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)) (sq_pos_of_pos hs)).trans_le hSq
  exact ⟨(wickVertexDyadic_projectedShell_norm S c.hbar wE wSq (U + U.adjoint)).trans
    (mul_le_mul_of_nonneg_left hSigned (sq_nonneg _)),
    wickVertexShellOrdered_transfer S c.hbar hE' hSq' (wickVertexDyadic_physicalSymmetry S (U + U.adjoint))⟩

end QG.Scalar.Fields
