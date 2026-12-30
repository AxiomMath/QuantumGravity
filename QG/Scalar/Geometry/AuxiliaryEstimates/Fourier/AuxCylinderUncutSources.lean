import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderHarmonicLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix

/-! Configuration and rate sources of the actual cylindrical strong limit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Uniform convergence of the complete finite list supplies uniform
convergence in each original cylindrical component. -/
theorem tendstoUniformlyOn_cylinderState_apply {T : Set ℝ} {u : ℕ → ℝ → CylinderReducedState}
    {v : ℝ → CylinderReducedState} (hu : TendstoUniformlyOn u v atTop T) (b : ReducedState) :
    TendstoUniformlyOn (fun n t => u n t b) (fun t => v t b) atTop T := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ε hε] with n hn t ht
  have h := hn t ht
  rw [dist_eq_norm] at h ⊢
  exact (norm_le_pi_norm (v t - u n t) b).trans_lt h

private theorem exists_cylinderHarmonicSource_of_uniform {T : Set ℝ} {u : ℕ → ℝ → CylinderL2}
    {v : ℝ → CylinderL2} (hu : TendstoUniformlyOn u v atTop T) (s : ℕ)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T,
      eLpNorm (cylinderWeightedMode (s+3) (fun l k => u n t (l,k))) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, cylinderCut n (u n t) = u n t)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) :
    ∃ g : ℝ → HarmonicLp p,
      (∀ t ∈ T, ∀ l, sourceDensity s (g t) l =ᵐ[volume] fun k => v t (l,k)) ∧
      TendstoUniformlyOn (fun n t => cylinderCutToSource s n hp (u n t)) g atTop T := by
  obtain ⟨w,hw,hs⟩ := exists_cylinderHarmonicLimit_of_uniformCauchy hu.uniformCauchySeqOn s hA hHigh hCut
  obtain ⟨g,hg,hgLim⟩ := hs hp
  exact ⟨g,fun t ht l => by
    rw [← tendsto_nhds_unique (hw.tendsto_at ht) (hu.tendsto_at ht)]
    exact hg t ht l,hgLim⟩

/-- The source increment in each configuration slot and both source
norms in each rate slot are built from the very same uncut densities. -/
theorem exists_cylinderConfigurationAndRateSources_of_uniform {T : Set ℝ}
    {u : ℕ → ℝ → CylinderReducedState} {v : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u v atTop T) (s : ℕ) {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b,
      eLpNorm (cylinderWeightedMode (s+3) (fun l k => u n t b (l,k))) 2 phaseFrequencyMeasure ≤ A)
    (hCut : ∀ᶠ n in atTop, ∀ t ∈ T, ∀ b, cylinderCut n (u n t b) = u n t b) :
    ∃ (g : ℝ → ReducedComponent → HarmonicLp 1) (r : ℝ → ReducedRate → RateSource),
      (∀ t ∈ T, ∀ j l, sourceDensity s (g t j) l =ᵐ[volume] fun k => v t (.inl j) (l,k)) ∧
      (∀ t ∈ T, ∀ j l, intersectionDensity s (r t j) l =ᵐ[volume] fun k => v t (.inr j) (l,k)) ∧
      (∀ j, TendstoUniformlyOn (fun n t => cylinderCutToSource s n (Or.inl rfl) (u n t (.inl j)))
        (fun t => g t j) atTop T) ∧
      (∀ t ∈ T, Tendsto (fun n => sourceRate s n (u n t)) atTop (𝓝 (r t))) := by
  classical
  have hs (b : ReducedState) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) :=
    exists_cylinderHarmonicSource_of_uniform (tendstoUniformlyOn_cylinderState_apply hu b) s hA
      (hHigh.mono fun _ hn t ht => hn t ht b) (hCut.mono fun _ hn t ht => hn t ht b) hp
  choose g hg hgLim using fun j : ReducedComponent => hs (.inl j) (p := 1) (Or.inl rfl)
  choose r₁ hr₁ hr₁Lim using fun j : ReducedRate => hs (.inr j) (p := 1) (Or.inl rfl)
  choose r₂ hr₂ hr₂Lim using fun j : ReducedRate => hs (.inr j) (p := 2) (Or.inr rfl)
  let r (t : ℝ) (j : ReducedRate) : RateSource := if ht : t ∈ T then
    ⟨(r₁ j t,r₂ j t),fun l => by
      filter_upwards [(hr₁ j t ht l).trans (hr₂ j t ht l).symm] with k hk
      rw [← congrFun (weightedMode_sourceDensity s (r₁ j t) l) k,
        ← congrFun (weightedMode_sourceDensity s (r₂ j t) l) k]
      simp only [weightedMode, hk]⟩ else 0
  refine ⟨fun t j => g j t,r,fun t ht j l => hg j t ht l,?_,hgLim,?_⟩
  · intro t ht j l
    simpa only [r, dite_eq_left ht, intersectionDensity] using hr₁ j t ht l
  · intro t ht
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_subtype_rng.mpr
    simp only [r, dite_eq_left ht]
    exact ((hr₁Lim j).tendsto_at ht).prodMk_nhds ((hr₂Lim j).tendsto_at ht)

end QG.Scalar.Geometry.AuxiliaryPrice
