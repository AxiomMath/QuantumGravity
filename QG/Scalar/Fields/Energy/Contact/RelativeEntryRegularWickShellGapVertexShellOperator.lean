import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellPlane

/-! The cut shell and the signed contact integral on the same finite partition. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition

/-- Construct the count-cut shell with the two physical ordered averages and
identify its uncut counterpart on the actual contact measure. All comparisons
use the same shell partition, modes and sector maps. -/
theorem wickVertexPhysicalShell_contact {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    {H : Hilbert} (S : Sectors H) (m cap : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (threshold : ℝ) (hOne : ∀ a : ℕ, (a : ℝ) < threshold → F a = 1)
    {C₁ C₂ : ℝ} (hC₁ : 2 * c.hbar ≤ C₁) (hC₂ : 2 * c.hbar^2 ≤ C₂) :
    let E := (S.fock c.hbar).energy
    let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral S
    let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
    let ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
    let Q := ((relativeEntry_countBandNumber ann ha).spectral S).P (Iio (threshold + 1))
    let e := c.hbar / (24*s*ℓ)
    ∃ I : Finset (WickVertexShellCell N), ∃ M L : Op H,
      (∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ) ∧
      (∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell s ℓ →
        ∃! t, t ∈ I ∧ k ∈ t.region) ∧
      (∃ B : WickVertexShellIndex I → (Fin 9 → ℕ) → Op H,
        ∃ A Mf Mg : WickVertexShellIndex I → ℝ,
        let d (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.1
        let i (t : WickVertexShellIndex I) (j : Fin 3) := (t.1 j).val.2
        let b (t : WickVertexShellIndex I) := t.2.1
        let a (t : WickVertexShellIndex I) := t.2.2
        let w (t : WickVertexShellIndex I) :=
          wickVertexCubeWidths (fun j => (2 : ℝ)^d t j * (1 / (N : ℝ)))
        let coeff (t : WickVertexShellIndex I) :=
          relativeEntry_wickShell_normalizedCoeff (w t)
            (wickVertexPlateauPhysicalSymbol c (a t 0) (a t 1) (a t 2) R ρ ℓ s (d t) (i t)
              (wickVertexShellFrameMultiplier C (i t) (b t) (a t)))
        let row (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) :=
          let X := (((s⁻¹ : ℝ) : ℂ) * coeff t n) • B t n
          X + X.adjoint
        (∀ t, 0 ≤ A t) ∧
        (∀ t n, ‖coeff t n‖ ≤ A t * ∏ j, relativeEntry_wickShellCosineWeight (n j)) ∧
        ‖M‖ ≤ ∑ t, wickVertexShellCubePrice s m cap (A t) (Mf t) (Mg t) ∧
        (∀ t n u v, ⟪u, B t n v⟫_ℂ = wickVertexCubeTranslatedForm C
          (wickVertexCubeCoefficientLabels (d t) (i t) (b t) n) S c.hbar m cap F u v) ∧
        M = relativeEntry_countOrderedAverages E Sq (C₁/s) (C₂/s^2)
          (((s * Real.sqrt s : ℝ) : ℂ) • (∑ t, ∑' n, row t n))
          wickVertexPlateauWindow_integrable) ∧
      (∀ u v : H.E,
        let K (x y : H.E) := ∫ p, wickVertexShellFramedKernel C c R ρ ℓ s I
          (S.wave (2+m) x) (S.wave (1+m) y) p ∂relativeEntry_wickShellMeasure m
        ⟪u, L v⟫_ℂ = (Real.sqrt s : ℂ) * (K u v + conj (K v u))) ∧
      (M - L).comp Q = 0 ∧ Q.comp (M - L) = 0 ∧
      (M - L).comp (E.P (Iio (e * (threshold + 1)))) = 0 ∧
      (M - L).comp (Sq.P (Iio (e^2 * (threshold + 1)))) = 0 ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*(C₁/s) ≤ |x-y|) → (E.P p).comp (M.comp (E.P q)) = 0) ∧
      (∀ {p q : Set ℝ}, MeasurableSet p → MeasurableSet q →
        (∀ x ∈ p, ∀ y ∈ q, 2*(C₂/s^2) ≤ |x-y|) → (Sq.P p).comp (M.comp (Sq.P q)) = 0) := by
  intro E Sq ann ha Q e
  obtain ⟨I, hI, hCover⟩ := wickVertexShellCover C.positive hs (zero_lt_one.trans_le hℓ)
  obtain ⟨B, U, A, Mf, Mg, hA, hCoeff, hB, hU, _, hNorm, hDQ, hQD, hE, hSq,
      hTransfer, hTransferSq, _⟩ :=
    wickVertexPhysicalShell_assembled C c R hρ hρ₀ hρ₁ hs hℓ I hI hCover
      S m cap F hF hCap threshold hOne hC₁ hC₂
  have hContact := wickVertexShellFramedKernel_matrix C c R hρ hρ₀ hρ₁ hℓ hs I hCover S m U hU
  exact ⟨I, _, _, hI, hCover, ⟨B, A, Mf, Mg, hA, hCoeff, hNorm, hB, rfl⟩,
    hContact, hDQ, hQD, hE, hSq, hTransfer, hTransferSq⟩

end QG.Scalar.Fields
