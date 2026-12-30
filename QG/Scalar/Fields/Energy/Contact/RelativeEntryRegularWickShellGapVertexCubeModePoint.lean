import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode

/-! Component measurability and reality of physical cosine modes. -/

noncomputable section

open Set MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

open private wickVertexCubeMode_uncut_cont
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeMode
open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine

/-- Each actual component, including its chosen face convention, is measurable. -/
theorem wickVertexCubeMode_measurable (P : WickVertexFramePatch) (s t : ℝ)
    (i : Axis → ℤ) (b : Option Bool) (n : Axis → ℕ) (a : Component) :
    Measurable (fun k => wickVertexCubeMode P s t i b n k a) := by
  convert (wickVertexCubeMode_uncut_cont P s t i b a n).measurable.indicator
    (wickVertexHalfOpenCube_measurable (s * t) i) using 1
  funext k
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i <;> simp [wickVertexCubeMode, hk]

/-- Conjugation fixes the real modes used for all three momentum slots. -/
theorem wickVertexCubeMode_conj (P : WickVertexFramePatch) (s t : ℝ)
    (i : Axis → ℤ) (b : Option Bool) (n : Axis → ℕ) (k : Space3) (a : Component) :
    conj (wickVertexCubeMode P s t i b n k a) = wickVertexCubeMode P s t i b n k a := by
  by_cases hk : k ∈ wickVertexHalfOpenCube (s * t) i
  · rw [wickVertexCubeMode, indicator_of_mem hk]
    have hf : conj (wickVertexCubePatchFibre P b (s⁻¹ • k) a) =
        wickVertexCubePatchFibre P b (s⁻¹ • k) a := by
      cases b <;> cases a <;> simp [wickVertexCubePatchFibre]
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hf, relativeEntry_wickShell_normalizedMode,
      Complex.conj_ofReal, map_prod, wickShellCosine]
  · rw [wickVertexCubeMode, indicator_of_notMem hk]
    simp

end QG.Scalar.Fields
