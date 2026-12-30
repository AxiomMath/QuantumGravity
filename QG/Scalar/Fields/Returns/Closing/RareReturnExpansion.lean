import QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters
import QG.Scalar.Fields.Returns.Laws.ClosingPulse

/-! The Rare law with the realized filters and the exact canonical single. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c}

/-- The physical filtered graph remainder for the exact two-kick history
implies Rare for its canonical return wave. The filter and single-column
rates follow from the realization and the return-wave estimate. -/
theorem rare_of_twoKick_filtered_remainder (w : Field x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (e : Canonical.Background x)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (D : RareGapCut) {r : Amp} (hr : Canonical.ReturnWave e (closingPulse c T z hz) r)
    (L b : ℕ → ℝ) (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (herror :
      let d := closingPulse c T z hz
      let cut := x.θ.boundary.cut.cut
      ∀ j ∈ Set.Ico (0 : ℝ) 1, ∃ (C : ℝ) (E : ℕ → ℝ),
        subpower atTop L E 0 ∧ ∀ᶠ n in atTop, ∃ v₀ q : ℂ, ‖q‖ = 1 ∧
          ∃ u₁ u₂ y : x.H.E,
            (S.wave 1 u₁ =ᵐ[volume]
              rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
            (∀ m, m ≠ 1 → S.wave m u₁ =ᵐ[volume] 0) ∧
            (S.wave 2 u₂ =ᵐ[volume] filteredRarePairSector c d
              (rareShearFilter cut (L n)) (rareGapFilter cut D (L n))) ∧
            (∀ m, m ≠ 2 → S.wave m u₂ =ᵐ[volume] 0) ∧
            let V := (x.F.scaling (L n)).symm (x.energyMap (exitRun w d (L n) (b n) x.o))
            let s := countScale L b n
            Graph (x.F.energy.power (j / 2)) (q • V - v₀ • x.F.o - (u₁ + (b n : ℂ) • u₂)) y ∧
              ‖y‖ ≤ C * s ^ 2 + E n * (|b n| / L n + b n ^ 2 + |b n| * s)) :
    Rare w (closingPulse c T z hz) r L b := by
  let d := closingPulse c T z hz
  let cut := x.θ.boundary.cut.cut
  let cA (n : ℕ) := rareShearFilter cut (L n)
  let cG (n : ℕ) := rareGapFilter cut D (L n)
  obtain ⟨v, hv, hv₀⟩ := exists_rareSingleVector S hr.1
  obtain ⟨A, _, _, hA, hA₀, _⟩ := rareReturnSingle_of_returnWave S hF e d hr L b hsmall hv hv₀
  have hA' :
      ∀ᶠ n in atTop, (S.wave 1 (A n) =ᵐ[volume]
        rareSingleSector (L n • toAmp c (Canonical.follow e (scaled (b n) d)))) ∧
        ∀ m, m ≠ 1 → S.wave m (A n) =ᵐ[volume] 0 :=
    hA.mono fun n hn => ⟨hn, hA₀ n⟩
  have hsingle := rareReturnSingle_rate_of_sectors S hF e d hr L b hsmall hv hv₀ A hA'
  obtain ⟨hAm, hGm, hAb, hGb, hAl, hGl⟩ := rareScalarFilters_spec x D L hsmall.1
  apply rare_of_filtered_rated_expansion w S hF d (closingPulse_closing c T z hz)
    hr.1 hr.2.1 L b hsmall hs hv hv₀ cA cG hAm hGm hAb hGb hAl hGl A hsingle
  intro j hj
  obtain ⟨C, E, hE, herr⟩ := herror j hj
  refine ⟨C, E, hE, ?_⟩
  filter_upwards [herr, hA] with n hn hAn
  obtain ⟨v₀, q, hq, u₁, u₂, y, hu₁, hu₁₀, hu₂, hu₂₀, hy, hyn⟩ := hn
  have he : u₁ = A n := by
    apply S.ext
    intro m
    by_cases hm : m = 1
    · subst m
      exact hu₁.trans hAn.symm
    · exact (hu₁₀ m hm).trans (hA₀ n m hm).symm
  subst u₁
  exact ⟨v₀, q, hq, u₂, hu₂, hu₂₀, y, hy, hyn⟩

end QG.Scalar.Fields
