import QG.Scalar.Fields.Returns.Gap.RareReturnBareSector
import QG.Scalar.Fields.Returns.Gap.RareReturnGapTransport
import QG.Scalar.Fields.Returns.Gap.RareReturnGapColumn

/-! The exact bare part of the realized two-kick derivative. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private undilate_free from QG.Scalar.Fields.Returns.Closing.RareReturnWord

variable {c : Constants} {x : Realized c}

/-- The two bare Stone columns, after the signed wait and inverse dilation,
are exactly the shear part of the registered filtered output on the original
Lebesgue momentum and finite spin sectors. -/
theorem rareReturn_gapNonlinear_bare_closed (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) {L : ℝ} (hL : 0 < L) {q₁ q₂ : x.H.E}
    (hq₁ : Graph ((A.form (shift (L • dilate L (amplitude c.hbar z)))).quadraticPart.stoneSpectrum
      S B).operator S.vac q₁)
    (hq₂ : Graph ((A.form (shift (L • dilate L (-freeFlight T (amplitude c.hbar z))))).quadraticPart.stoneSpectrum
      S B).operator S.vac q₂) :
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    let v := (x.F.scaling L).symm (τ • (x.F.free (L*T) q₁ + q₂))
    S.wave 2 v =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz)
      (rareShearFilter x.θ.boundary.cut.cut L) 0 ∧
      ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0 := by
  intro τ v
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hcut : x.θ.boundary.cut.cut = A.cut := by
    rw [hx]
    rfl
  have hτ : τ = (-1 / (c.hbar : ℂ)) * Complex.I := by
    simp [τ, Complex.ofReal_div]
  have hs₂ : ScalarOnly (-freeFlight T (amplitude c.hbar z)) := by
    filter_upwards [hs] with k hk i j
    simp [freeFlight, hk i j]
  let D := (x.F.scaling L).symm
  let p₁ := D (τ • q₁)
  let p₂ := D (τ • q₂)
  have h₁ := rareReturn_bare_opening_wave A S B hL hz.1 hs hq₁
  have h₂ := rareReturn_bare_opening_wave A S B hL
    (amplitude_neg (freeFlight_valid T hz.1)) hs₂ hq₂
  change (S.wave 2 ((S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q₁))
      =ᵐ[volume] _) ∧ (∀ n, n ≠ 2 →
      S.wave n ((S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q₁))
        =ᵐ[volume] 0) at h₁
  change (S.wave 2 ((S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q₂))
      =ᵐ[volume] _) ∧ (∀ n, n ≠ 2 →
      S.wave n ((S.scaling L).symm (((-1 / (c.hbar : ℂ)) * Complex.I) • q₂))
        =ᵐ[volume] 0) at h₂
  have hp₁ : S.wave 2 p₁ =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter A.cut L) 0 (amplitude c.hbar z) := by
    simpa only [p₁, D, hF, hτ, Sectors.fock] using h₁.1
  have hp₂ : S.wave 2 p₂ =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter A.cut L) 0
        (-freeFlight T (amplitude c.hbar z)) := by
    simpa only [p₂, D, hF, hτ, Sectors.fock] using h₂.1
  have hp₁₀ (n : ℕ) (hn : n ≠ 2) : S.wave n p₁ =ᵐ[volume] 0 := by
    simpa only [p₁, D, hF, hτ, Sectors.fock] using h₁.2 n hn
  have hp₂₀ (n : ℕ) (hn : n ≠ 2) : S.wave n p₂ =ᵐ[volume] 0 := by
    simpa only [p₂, D, hF, hτ, Sectors.fock] using h₂.2 n hn
  have hv : v = x.F.free T p₁ + p₂ := by
    simp only [v, p₁, p₂, D, smul_add, map_add, ← undilate_free S hF hL T, map_smul]
  rw [hv, hF, hcut]
  exact rareReturn_openingPairSector_close S c T z hz _ _ hp₁ hp₂ hp₁₀ hp₂₀

/-- Only the installed corrections to the opening singles and pure shear
pairs remain. The canonical bare part has zero comparison error. -/
theorem rareReturn_gapNonlinear_filtered_derivative {factors : Factors x}
    (hAssigned : Assigned x factors) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (cut : RareGapCut) {L : ℝ} (hL : 0 < L) (p M₁ M₂ : ℝ) :
    let d := closingPulse c T z hz
    let g₁ := L • dilate L (amplitude c.hbar z)
    let g₂ := L • dilate L (-freeFlight T (amplitude c.hbar z))
    let τ := ((-1 / c.hbar : ℝ) : ℂ) * Complex.I
    (∀ a₁ a₂ : x.H.E,
      (S.wave 1 a₁ =ᵐ[volume] rareSingleSector g₁) →
      (∀ n, n ≠ 1 → S.wave n a₁ =ᵐ[volume] 0) →
      (S.wave 1 a₂ =ᵐ[volume] rareSingleSector g₂) →
      (∀ n, n ≠ 1 → S.wave n a₂ =ᵐ[volume] 0) →
      RareReturnGapColumnEstimate x S d cut L T p M₁ a₁ a₂) →
    (∀ q₁ q₂ : x.H.E,
      Graph (((A.form (shift g₁)).quadraticPart).stoneSpectrum S B).operator S.vac q₁ →
      Graph (((A.form (shift g₂)).quadraticPart).stoneSpectrum S B).operator S.vac q₂ →
      x.F.energy.graphBound p (rareReturn_twoKickMapDefect x L T (τ • q₁) (τ • q₂)) (M₂/L)) →
    x.F.energy.graphBound p (rareReturn_exitDerivative w d L -
      rareReturn_filteredPairColumn S d (closingPulse_closing c T z hz) cut L) ((M₁ + M₂)/L) := by
  intro d g₁ g₂ τ hGap hQuad
  obtain ⟨a₁, a₂, q₁, q₂, ha₁, ha₁₀, ha₂, ha₂₀, hq₁, _, hq₂, _, hd⟩ :=
    rareReturn_exitDerivative_mapDefects hAssigned w A S B hx z hz T hL
  let bare := (x.F.scaling L).symm (τ • (x.F.free (L*T) q₁ + q₂))
  obtain ⟨hA, hA₀⟩ := rareReturn_gapNonlinear_bare_closed A S B hx z hz hs T hL hq₁ hq₂
  have hZero : x.F.energy.graphBound p (bare - bare) (0/L) := by
    rw [sub_self, zero_div]
    exact ⟨0, graphMem.mpr (Submodule.zero_mem _), by rw [norm_zero]⟩
  simpa only [zero_add] using rareReturn_filtered_pair_of_mapDefects S w d
    (closingPulse_closing c T z hz) cut L T p 0 M₁ M₂ hd hA hA₀ hZero
    (hGap a₁ a₂ ha₁ ha₁₀ ha₂ ha₂₀) (hQuad q₁ q₂ hq₁ hq₂)

end QG.Scalar.Fields
