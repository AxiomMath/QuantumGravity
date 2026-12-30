import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicGraphTransfer

/-! A Stone matrix element on projected coherent inputs identifies the
spectral graph on the full cut. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Spectral

/-- For a native Stone spectrum, it suffices to certify graph membership
on projected total vectors and to test the outputs against the original
total family. The reference operator is bounded on the cut. -/
theorem faceSpectrum_cut_graph_of_total {H : Hilbert} {ι : Type*}
    {e : ι → H.E} (he : Total e) (A : Spectrum H) (P X : Op H)
    (h : ∀ i, ∃ y, Graph (A.mult freq) (P (e i)) y ∧
      ∀ j, ⟪e j,y⟫_ℂ = ⟪e j,X (P (e i))⟫_ℂ) :
    ∀ x, P x = x → Graph (A.mult freq) x (X x) := by
  let M := P.prod (X.comp P)
  let V := (A.mult freq).graph.comap M.toLinearMap
  have hV : IsClosed (V : Set H.E) := (multClosed A freqMeas).preimage M.continuous
  have hSpan : Submodule.span ℂ (range e) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply graphMem.mp
    change Graph (A.mult freq) (P (e i)) (X (P (e i)))
    obtain ⟨y, hy, hMatrix⟩ := h i
    rwa [← eqByTotal he hMatrix]
  intro x hx
  have hxV : x ∈ V := hV.closure_subset_iff.mpr hSpan (((totalSpan _).mp he) x)
  have hxGraph : Graph (A.mult freq) (P x) (X (P x)) := graphMem.mpr hxV
  rwa [hx] at hxGraph

end QG.Scalar.Laboratory
