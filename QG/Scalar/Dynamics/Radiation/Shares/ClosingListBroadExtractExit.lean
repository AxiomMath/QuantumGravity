import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedExit

/-! Fitted prices on extracted subsequences determine the full divergent-count exit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private inverse_subpower_of_no_frequent_small
  from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {d : History} {L b : ℕ → ℝ} {r : Amp}

theorem largeExit_of_clock_extract_prices (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f) (shift : PhysicalShift w)
    (hEnergy : ∀ p ≥ (0:ℝ), QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap univ p p)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle univ 1 1)
    (hFix : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hd : closing c d) (hr : Canonical.ReturnWave e d r)
    (W : Canonical.RadialDelay.Windows) (hs : SmallSignal L b)
    (ht : Tendsto (countScale L b) atTop atTop)
    (h : ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
      ((∃ a : ℕ, 128 ≤ a ∧ ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16 : ℝ)/a)) ∨
        (subpower atTop L (fun n => |b n|⁻¹) 0 ∧
          (Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0) ∨
            (∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ)))))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y grad fit,
        FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedChargePrices w f S d (L ∘ φ) (b ∘ φ) y grad fit ∧
          FittedMomentPrices w f S d (L ∘ φ) (b ∘ φ) y grad fit) :
    LargeExit w d r L b := by
  apply largeExit_of_extraction w d r
  intro P hP
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hP
  let clock (n : ℕ) := (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))
  have hClockNonneg (n : ℕ) : 0 ≤ clock n := by
    dsimp only [clock]
    positivity
  have hRegime : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∃ a : ℕ, 128 ≤ a ∧ ∀ᶠ n in atTop, |b (φ (ψ n))| ≤ (L (φ (ψ n)))^(-(16 : ℝ)/a)) ∨
        (subpower atTop (L ∘ φ ∘ ψ) (fun n => |b (φ (ψ n))|⁻¹) 0 ∧
          (Tendsto (clock ∘ φ ∘ ψ) atTop (𝓝 0) ∨
            ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ clock (φ (ψ n))))) := by
    by_cases hSmallFreq : ∃ a : ℕ, 128 ≤ a ∧
        ∃ᶠ n in atTop, |b (φ n)| ≤ (L (φ n))^(-(16 : ℝ)/a)
    · obtain ⟨a, ha, hFreq⟩ := hSmallFreq
      obtain ⟨ψ, hψ, hSmall⟩ := extraction_of_frequently_atTop hFreq
      exact ⟨ψ, hψ, .inl ⟨a, ha, Eventually.of_forall hSmall⟩⟩
    · have hBroad := inverse_subpower_of_no_frequent_small (hs.1.comp hφ.tendsto_atTop) hSmallFreq
      by_cases hZero : Tendsto (clock ∘ φ) atTop (𝓝 0)
      · exact ⟨id, strictMono_id, .inr ⟨hBroad, .inl hZero⟩⟩
      · have hFreq : ∃ ε > (0 : ℝ), ∃ᶠ n in atTop, ε ≤ clock (φ n) := by
          by_contra hNo
          apply hZero
          apply tendsto_order.2
          refine ⟨fun ε hε => Eventually.of_forall fun n => hε.trans_le (hClockNonneg (φ n)), ?_⟩
          intro ε hε
          exact (not_frequently.mp fun hFrequent => hNo ⟨ε, hε, hFrequent⟩).mono
            fun _ hn => lt_of_not_ge hn
        obtain ⟨ε, hε, hFreq⟩ := hFreq
        obtain ⟨ψ, hψ, hLower⟩ := extraction_of_frequently_atTop hFreq
        exact ⟨ψ, hψ, .inr ⟨fun η hη => hψ.tendsto_atTop.eventually (hBroad η hη),
          .inr ⟨ε, hε, Eventually.of_forall hLower⟩⟩⟩
  obtain ⟨ψ, hψ, hReg⟩ := hRegime
  have hTop : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hs' : SmallSignal (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) := ⟨hs.1.comp hTop, hs.2.comp hTop⟩
  obtain ⟨χ, hχ, hPrices⟩ := h hs' (ht.comp hTop) hReg
  have hFinal := hTop.comp hχ.tendsto_atTop
  exact ⟨φ ∘ ψ ∘ χ, fun n => hP (ψ (χ n)),
    largeExit_of_fitted_point w f S hF ha shift hEnergy hParticle hFix hd₀ hRadial
      hd hr ⟨hs.1.comp hFinal, hs.2.comp hFinal⟩ (ht.comp hFinal) hPrices⟩

end QG.Scalar.Dynamics.Radiation
