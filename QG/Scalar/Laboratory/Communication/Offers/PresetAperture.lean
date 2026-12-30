import QG.Scalar.Laboratory.Communication.Apertures.CanonicalAperture
import QG.Scalar.Laboratory.Communication.Offers.PresetScale
import QG.Scalar.Laboratory.Communication.Offers.UnitController

/-! The actual carried controller has a finite resolved aperture with
all working axes and both clock orientations approximated at once. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.Timing
open ScalarModel.Lab (Aperture Frequency Program projectOn resolvedSlot)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m r : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ Rbank η : ℝ}
  {T : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- Choose the aperture's low dimension bound and radius threshold at
unit scale. At all sufficiently large physical stages, every radius
above that threshold admits the specified high lists and the dilated
extra low list, while approximating the actual working and clock axes. -/
theorem UnitController.eventually_presetAperture (K : UnitController E₀ install₀ F₀ T Rbank η r)
    {mExtra : ℕ} (extra : Fin mExtra → Amp) (hExtra : ∀ i, Annular (extra i))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ (mLow : ℕ) (R₀ : ℝ), 1 ≤ R₀ ∧
      ∀ᶠ j : ℕ in atTop, ∀ (E : Equipment w (physicalS j) n) R, R₀ ≤ R →
        ∀ (nHigh : Fin 40 → ℕ) (high : (l : Fin 40) → Fin (nHigh l) → Amp),
          (∀ l i, resolvedSlot c j R (high l i) (some l)) →
          (∀ l, ∃ i, ampLp (high l i) ≠ 0) →
          ∃ (P : DS.Modes) (Z : Aperture w j P.d),
            P.d ≤ mLow + mExtra + ∑ l, nHigh l ∧
            Z.f = P.b ∧ Z.R = R ∧ Z.P = QG.Scalar.Laboratory.labApertureProjection x P ∧
            (∀ l i, projectOn Z.f (high l i) =ᵐ[volume] high l i) ∧
            (∀ i, projectOn Z.f (dilate (physicalS j) (extra i)) =ᵐ[volume]
              dilate (physicalS j) (extra i)) ∧
            Canonical.Timing.approximates Z E.modes
              (ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank) τ := by
  let _ : Finite Preset := Fields.preset_finite
  let low : (StageIndex n × Bool) ⊕ ((Preset × Frequency r) × Bool) → Amp
    | .inl (i, false) => E₀.modes.q i
    | .inl (i, true) => E₀.modes.p i
    | .inr ((s, k), false) => K.bank.f s k
    | .inr ((s, k), true) => realMate (K.bank.f s k)
  have hCompact : IsCompact (ampLp '' Set.range low) :=
    ((Set.finite_range low).image ampLp).isCompact
  have hValid : ∀ f ∈ Set.range low, Amplitude f := by
    rintro _ ⟨u, rfl⟩
    rcases u with ⟨i, b⟩ | ⟨⟨s, k⟩, b⟩
    · cases b
      · exact (E₀.modes.skew.1 i).1
      · exact (E₀.modes.skew.1 i).2
    · cases b
      · exact (K.bank.smooth s k).1.1
      · exact mate_valid (K.bank.smooth s k).1.1
  obtain ⟨mLow, _, R₀, hR₀, _, hAperture⟩ :=
    ApertureLists.exists_aperture_with_compact_low_append w E₀.a E₀.B E₀.b E₀.hx
      hCompact hValid extra hExtra hτ
  refine ⟨mLow, R₀, hR₀, hAperture.mono fun j hj E R hR nHigh high hHigh hNonzero => ?_⟩
  obtain ⟨P, Z, hBound, hf, hZR, hP, hHighExact, _, hExtraExact, hApprox⟩ :=
    hj R hR nHigh high hHigh hNonzero
  refine ⟨P, Z, hBound, hf, hZR, hP, hHighExact, hExtraExact, ?_⟩
  exact ApertureLists.preset_approximates_of_compact_low (K := Set.range low) Z E₀.axes E.axes K.bank _
    (ScaledBank.bank_f E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (fun i => ⟨⟨.inl (i, false), rfl⟩, ⟨.inl (i, true), rfl⟩⟩)
    (fun s k => ⟨⟨.inr ((s, k), false), rfl⟩, ⟨.inr ((s, k), true), rfl⟩⟩) hApprox

end QG.Scalar.Measurements.Laboratory
