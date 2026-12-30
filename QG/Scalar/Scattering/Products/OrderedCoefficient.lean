import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Spectral.Calculus

/-! Coefficient extraction and extension on the maximal spectral graph. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition QG.Spectral
open private complex_coeff_real_power_zero from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

private theorem vector_coeff_real_power_zero {H : Hilbert} {v : ℕ → H.E}
    (h : ∀ t : ℝ, HasSum (fun n => (t : ℂ)^n • v n) 0) (n : ℕ) : v n = 0 := by
  apply ext_inner_left ℂ
  intro z
  rw [inner_zero_right]
  apply complex_coeff_real_power_zero (a := fun k => ⟪z, v k⟫_ℂ) _ n
  intro t
  simpa only [map_smul, map_zero, innerSL_apply_apply, smul_eq_mul, mul_comm] using
    (h t).mapL (innerSL ℂ z)

/-- A real power series taking values in a spectral graph has each pair of
coefficients in that graph. -/
theorem orderedCoefficient {H : Hilbert} {G : Spectrum H} (v w : ℕ → H.E)
    (h : ∀ t : ℝ, ∃ u y, HasSum (fun n => (t : ℂ)^n • v n) u ∧
      HasSum (fun n => (t : ℂ)^n • w n) y ∧ Graph G.operator u y)
    (n : ℕ) : Graph G.operator (v n) (w n) := by
  apply (graphBandIff G freqMeas).mpr
  intro m
  let A := G.bounded (cut freq m)
  let P := G.P (band freq m)
  have hZero (t : ℝ) : HasSum (fun k => (t : ℂ)^k • (A (v k) - P (w k))) 0 := by
    obtain ⟨u, y, hu, hy, hGraph⟩ := h t
    have hBand : A u = P y := (graphBandIff G freqMeas).mp hGraph m
    simpa only [map_smul, ← smul_sub, hBand, sub_self] using (hu.mapL A).sub (hy.mapL P)
  exact sub_eq_zero.mp (vector_coeff_real_power_zero hZero n)

/-- A bounded spectral graph prescription on a family extends to its closed complex span. -/
theorem orderedGraph_span {ι : Type} {H : Hilbert} {G : Spectrum H}
    (p : ι → H.E) (T : Op H) (h : ∀ i, Graph G.operator (p i) (T (p i)))
    {v : H.E} (hv : v ∈ (Submodule.span ℂ (Set.range p)).topologicalClosure) :
    Graph G.operator v (T v) := by
  apply (graphBandIff G freqMeas).mpr
  intro m
  let A := G.bounded (cut freq m) - (G.P (band freq m)).comp T
  have hRange : Set.range p ⊆ (A.ker : Set H.E) := by
    rintro _ ⟨i, rfl⟩
    exact sub_eq_zero.mpr ((graphBandIff G freqMeas).mp (h i) m)
  have hKer : v ∈ A.ker :=
    closure_minimal (Submodule.span_le.mpr hRange) A.isClosed_ker hv
  exact sub_eq_zero.mp hKer

end QG.Scalar.Scattering
