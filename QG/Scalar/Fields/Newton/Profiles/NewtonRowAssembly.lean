import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedSpectrum

/-! Assembly of the first-charge graph from the rounded coarse rows. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition

namespace QG.Scalar.Fields

open QG.Scalar.Binding.SpectralBlockSum (blockSpectrum blockSpectrum_cut blockSpectrum_graph)
open Scattering (coarseRowTrialCharge measurable_coarseRowTrialCharge)

set_option autoImplicit false

/-- For exhausting rows, event agreement on the input vector and the rounded
row graphs determine the global first-charge graph. -/
theorem newton_row_assembly {H : Hilbert} (A : Spectral H Four)
    (F : QG.Scalar.Binding.FixedRowHilbertSum H) (hFixed : F.fixed = 1)
    (R : ∀ i : Option ℕ, Spectral (F.block i) Four) (q : ℕ → ℝ) (u z : H.E)
    (hEvents : ∀ (i : ℕ) U, MeasurableSet U →
      F.coordinates (A.P U u) (some i) =
        (R (some i)).P (coarseRowTrialCharge q i ⁻¹' U) (F.coordinates u (some i)))
    (hGraphs : ∀ i : ℕ,
      Graph ((R (some i)).mult fun p => ((coarseRowTrialCharge q i p).1 : ℂ))
        (F.coordinates u (some i)) (F.coordinates z (some i))) :
    Graph (A.mult fun p => (p.1 : ℂ)) u z := by
  let first : Four → ℂ := fun p => (p.1 : ℂ)
  have hFirst : Measurable first := by unfold first; fun_prop
  let rows : ∀ i : Option ℕ, Spectral (F.block i) Four
    | none => R none
    | some i => (marginal (R (some i)) (measurable_coarseRowTrialCharge q i)).spectral
  let S := blockSpectrum F.coordinates rows
  have hNone (v : H.E) : F.coordinates v none = 0 := by
    apply Subtype.ext
    change (F.coordinates v none).val = 0
    rw [F.coordinates_none, hFixed, sub_self, zero_apply]
  have hAssembled : Graph (S.mult first) u z := by
    apply (blockSpectrum_graph F.coordinates rows hFirst u z).mpr
    intro i
    cases i with
    | none =>
      rw [hNone u, hNone z]
      exact ⟨Submodule.zero_mem _, map_zero _⟩
    | some i =>
      exact (marginalGraph (R (some i)) (measurable_coarseRowTrialCharge q i) hFirst _ _).mpr
        (hGraphs i)
  have hCuts (U : Set Four) (hU : MeasurableSet U) : A.P U u = S.P U u := by
    apply F.coordinates.injective
    apply lp.ext
    funext i
    cases i with
    | none => rw [hNone, hNone]
    | some i =>
      rw [blockSpectrum_cut F.coordinates rows hU u (some i)]
      exact hEvents i U hU
  have hCyclic := cyclicMatch (fromSpectral A) ((fromSpectral S).repr u)
    (fun U hU => (hCuts U hU).trans ((fromSpectral S).indicator hU u).symm)
  have hLaw : A.law u = S.law u := hCyclic.1
  obtain ⟨hDomain, hValue⟩ := (graphSpectral S hFirst).mp hAssembled
  exact (graphSpectral A hFirst).mpr ⟨hLaw.symm ▸ hDomain,
    (hCyclic.2 first).trans hValue⟩

end QG.Scalar.Fields
