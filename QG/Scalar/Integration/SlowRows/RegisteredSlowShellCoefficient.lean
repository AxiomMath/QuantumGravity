import QG.Scalar.Integration.SlowRows.RegisteredSlowCubeProfile
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellAssembly

/-! The physical cosine series before the occupied count insertion. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields

set_option autoImplicit false

variable {N : ℕ} {I : Finset (WickVertexShellCell N)}

def slowShellSymbol (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (k : ℕ) (t : WickVertexShellIndex I) : (Fin 9 → ℝ) → ℂ :=
  slowCubeSymbol C c cut k (fun j => (t.1 j).val.1) (fun j => (t.1 j).val.2) t.2.1 t.2.2

def slowShellCoefficient (C : WickVertexCubeFamily N) (c : Constants) (cut : ShearCut)
    (k : ℕ) (t : WickVertexShellIndex I) : (Fin 9 → ℕ) → ℂ :=
  relativeEntry_wickShell_normalizedCoeff
    (wickVertexCubeWidths (fun j => (2 : ℝ) ^ (t.1 j).val.1 * (1 / (N : ℝ))))
    (slowShellSymbol C c cut k t)

def slowShellLabels (t : WickVertexShellIndex I) (n : Fin 9 → ℕ) : Fin 3 → WickVertexCubeLabel N :=
  wickVertexCubeCoefficientLabels (fun j => (t.1 j).val.1) (fun j => (t.1 j).val.2) t.2.1 n

def slowShellComponent (C : WickVertexCubeFamily N) (t : WickVertexShellIndex I)
    (n : Fin 9 → ℕ) (p : Shell 3) (a : Spins 3) : ℂ :=
  ∏ j, C.mode (slowShellLabels t n j) (p j) (a j)

end QG.Scalar.Integration.RegisteredSplitting
