import QG.Scalar.Fields.Newton.Angular.HighPriceComposite

/-! Addition of fixed-scale phase prices. -/

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open Geometry.Dirichlet

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- A finite sum retains a uniform phase price on the common set of inputs. -/
theorem high_price_sum {Z : Set E} (I : Finset ℕ) {f : ℕ → E → ℝ}
    (hf : ∀ i ∈ I, HighPhasePrice Z (f i)) :
    HighPhasePrice Z (fun z => ∑ i ∈ I, f i z) := by
  have hOuter : ContDiff ℝ ∞ (fun a : I → ℝ => ∑ i : I, a i) :=
    ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i
  have hSum : (fun z : E => ∑ i : I, f i z) = fun z => ∑ i ∈ I, f i z := by
    funext z
    rw [← Finset.sum_attach I (fun i => f i z), Finset.attach_eq_univ]
  rw [← hSum]
  exact HighPhasePrice.comp hOuter (f := fun i : I => f i) (fun i => hf i i.property)

/-- The phase price passes to the sum of two functions on the same set. -/
theorem HighPhasePrice.add {Z : Set E} {f g : E → ℝ}
    (hf : HighPhasePrice Z f) (hg : HighPhasePrice Z g) :
    HighPhasePrice Z (fun z => f z + g z) := by
  let u : Fin 2 → E → ℝ := ![f, g]
  have hPrice (i : Fin 2) : HighPhasePrice Z (u i) := by
    fin_cases i
    · exact hf
    · exact hg
  exact HighPhasePrice.comp ((contDiff_apply ℝ ℝ (0 : Fin 2)).add
    (contDiff_apply ℝ ℝ (1 : Fin 2))) hPrice

end QG.Scalar.Fields
