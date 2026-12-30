import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandEvent

/-! Strong continuity on the vacuum supplies a common duration modulus
for the conjugate count projection on exterior packets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

theorem sharpReturn_conjugateProjection_continuous (U : ℝ → Unitary H H)
    (hU : ∀ v : H.E, Continuous fun t => U t v) (P : Op H) (v : H.E) :
    Continuous fun t => (U t).symm (P (U t v)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hi (u : H.E) : Tendsto (fun s => (U s).symm u) (𝓝 t) (𝓝 ((U t).symm u)) := by
    have he (s : ℝ) : dist ((U s).symm u) ((U t).symm u) =
        dist (U s ((U t).symm u)) (U t ((U t).symm u)) := by
      rw [← (U s).isometry.dist_eq ((U s).symm u), (U s).apply_symm_apply, (U t).apply_symm_apply,
        dist_comm u]
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp_rw [he]
    exact tendsto_iff_dist_tendsto_zero.mp ((hU ((U t).symm u)).continuousAt (x := t)).tendsto
  exact unitary_tendsto_apply (U := fun s => (U s).symm) (V := (U t).symm) hi
    ((P.continuous.comp (hU v)).continuousAt (x := t)).tendsto

theorem sharpReturn_localBandBra_uniformContinuousOn (S : Sectors H)
    {V : Set Space3} (hV : MeasurableSet V) {E : Set ℝ} (hE : MeasurableSet E)
    (U : ℝ → Unitary H H) (hcont : ∀ v : H.E, Continuous fun t => U t v)
    (hU : ∀ t (g : Amp), Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, U t (S.displacement g v) = S.displacement g (U t v))
    {I : Set ℝ} (hI : IsCompact I) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ s ∈ I, ∀ t ∈ I, dist s t < δ →
      ∀ v : H.E, ‖v‖ = 1 → v ∈ sharpOffBand S V →
      let P := ((sharpBandCount V hV).spectral S).P E
      dist ((U s).symm (P (U s v))) ((U t).symm (P (U t v))) < ρ := by
  let P := ((sharpBandCount V hV).spectral S).P E
  have h := sharpReturn_conjugateProjection_continuous U hcont P S.vac
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (hI.uniformContinuousOn_of_continuous h.continuousOn) ρ hρ
  refine ⟨δ,hδ,fun s hs t ht hd v hvN hv => ?_⟩
  change dist ((U s).symm (P (U s v))) ((U t).symm (P (U t v))) < ρ
  rw [sharpReturn_localBandBra_dist S hV hE (U s) (U t) (hU s) (hU t) hvN hv]
  exact hmod s hs t ht hd

end QG.Scalar.Fields
