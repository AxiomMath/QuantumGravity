import QG.Scalar.Scattering.Radial.RadialSobolevPrice

/-! The product derivative graph specialized to the actual ordered spectator section. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

open private spectatorRestWave memLp_spectatorRestWave from QG.Scalar.Scattering.Radial.RadialSpectator

abbrev ActiveSpectatorRestBase (n k : ℕ) := Shell k × (Space3 × Shell (2+n))

def activeSpectatorRestMeasure (n k : ℕ) : Measure (ActiveSpectatorRestBase n k) :=
  (volume : Measure (Shell k)).prod ((volume : Measure Space3).prod (occupationRestMeasure n))

/-- The canonical active rest half density at a fixed spectator spin. -/
def activeSpectatorRestHalfDensity {c : Constants} {x : Realized c} (ϑ : Cutoff) (n k : ℕ)
    (u : x.H.E) (a : Spins k) (i : Spins (2+n)) :
    RadialProductL2 (activeSpectatorRestMeasure n k) :=
  (memLp_spectatorRestWave ϑ n k u a i).toLp _

theorem activeSpectatorRestHalfDensity_ae {c : Constants} {x : Realized c} (ϑ : Cutoff)
    (n k : ℕ) (u : x.H.E) (a : Spins k) (i : Spins (2+n)) :
    activeSpectatorRestHalfDensity ϑ n k u a i =ᵐ[
      (activeSpectatorRestMeasure n k).prod (volume : Measure ℝ)]
    fun z => restWave ϑ z.1.2.1 z.1.2.2 (spectator x u z.1.1 a) z.2 i :=
  (memLp_spectatorRestWave ϑ n k u a i).coeFn_toLp

/-- On actual ordered active sections, an integrated radial derivative
graph suffices for the moving-band estimate. The null fibres lie outside
the common compact phase bounds and require no derivative estimate. -/
theorem activeBand_physical_spectator_radial_graph_price (d : Data) (ϑ : Cutoff) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c : Constants} {x : Realized c} (n k : ℕ)
      (ψ : x.H.E) (s : Spins k) (i : Spins (2+n))
      (j : ℕ) {a b : ℝ} (_hab : a < b) {S : Set ℝ}
      (hS : MeasurableSet S) (_hInc : Ioo a b ⊆ S)
      (g : RadialProductL2 (activeSpectatorRestMeasure n k))
      {m₀ E₁ : ℝ} (_hm₀ : 0 < m₀) (_hE₁ : 0 < E₁),
      let v : ActiveSpectatorRestBase n k → Space3 := fun z => z.2.1
      let u := activeSpectatorRestHalfDensity ϑ n k ψ s i
      (∀ᵐ z ∂activeSpectatorRestMeasure n k,
        (∀ᵐ y ∂volume, restWave ϑ (v z) z.2.2 (spectator x ψ z.1 s) y i = 0) ∨
        ∃ (f : ℝ → ℂ), ContDiff ℝ ∞ f ∧ (∀ y ∉ Ioo a b, f y = 0) ∧
          (∀ᵐ y ∂volume, restWave ϑ (v z) z.2.2 (spectator x ψ z.1 s) y i = f y) ∧
          (∀ᵐ y ∂volume, g (z,y) = deriv f y) ∧
          ∀ y ∈ Icc a b, m₀ ≤ massAt ϑ y ∧ (momentumAt ϑ (v z) y).1 ≤ E₁) →
      ∀ t ≠ (0 : ℝ),
      let m := m₀^2/E₁
      let K := (2*E₁)/(m/2)
      let sign := if 0 < t then Complex.I else -Complex.I
      ‖productRadialConjugate ϑ (measurable_fst.comp measurable_snd)
          (compressedRadialBandOperator ϑ (width d j) hS) t u - sign • u‖^2 ≤
        (C / (width d j * (|t| * m / (4 * Real.pi)))^(N+1))^2 * ‖u‖^2 +
        ((radialMultiplierBound ϑ + 1)^2 / (|t| * m / 2)) *
          (2 * (b-a) * (‖g‖^2 + K^2 * ‖u‖^2)) := by
  obtain ⟨C, hC, hp⟩ := activeBand_product_signed_radial_graph_price d ϑ N
  refine ⟨C, hC, ?_⟩
  intro c x n k ψ s i j a b hab S hS hInc g m₀ E₁ hm₀ hE₁
  dsimp only
  intro hcol t ht
  let u := activeSpectatorRestHalfDensity ϑ n k ψ s i
  refine hp (activeSpectatorRestMeasure n k) (measurable_fst.comp measurable_snd) j
    hab hS hInc u g hm₀ hE₁ ?_ t ht
  have hu := Measure.ae_ae_eq_curry_of_prod (activeSpectatorRestHalfDensity_ae ϑ n k ψ s i)
  filter_upwards [hcol, hu, ae_radialSection_coe (Lp.memLp u), ae_radialSection_coe (Lp.memLp g)]
    with z hz hraw hus hgs
  rcases hz with hzero | ⟨f, hf, hfs, he, hD, hband⟩
  · refine Or.inl (Lp.ext ?_)
    filter_upwards [hus, hraw, hzero, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with y h₁ h₂ h₃ h₄
    exact h₁.trans (h₂.trans (h₃.trans h₄.symm))
  · refine Or.inr ⟨f, hf, hfs, Lp.ext ?_, hgs.trans hD, hband⟩
    filter_upwards [hus, hraw, he, (freeRadialSchwartz ϑ z.2.1 0 hf hfs).coeFn_toLp 2 volume]
      with y h₁ h₂ h₃ h₄
    refine h₁.trans (h₂.trans (h₃.trans ?_))
    change f y = ((freeRadialSchwartz ϑ z.2.1 0 hf hfs).toLp 2 volume) y
    rw [h₄]
    change f y = freeRadialColumn ϑ z.2.1 f 0 y
    simp [freeRadialColumn, cis]

end QG.Scalar.Scattering
