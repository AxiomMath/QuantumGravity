import QG.Scalar.Integration.SlowRows.RegisteredSlowShape
import QG.Scalar.Integration.Operations.DyadicClockMesh
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellFrame

/-! Physical momentum chart and framed symbol of one slow cube. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Fields Boson

set_option autoImplicit false

def slowTemplateMomenta {N : ℕ}
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N}) (x : Fin 9 → ℝ) : Shell 3 :=
  wickVertexMomenta (wickVertexCubeChart (fun _ => 1 / (N : ℝ)) (fun j => (i j).val) x)

def slowCubeProfile {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Spins 3) (w : SlowShapeParameters) (x : Fin 9 → ℝ) : ℂ :=
  wickVertexShellFrameMultiplier C i b a x • slowShape c cut a w (slowTemplateMomenta i x)

def slowCubeSymbol {N : ℕ} (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (k : ℕ) (d : Fin 3 → ℤ) (i : Fin 3 → {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N})
    (b : Fin 3 → Option Bool) (a : Spins 3) (x : Fin 9 → ℝ) : ℂ :=
  let ρ : Fin 3 → ℝ := fun j => (2 : ℝ) ^ d j
  slowShapeFactor ρ • slowCubeProfile C c cut i b a (slowShapeParameters (r k) ρ) x

end QG.Scalar.Integration.RegisteredSplitting
