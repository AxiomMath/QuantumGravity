import QG.Scalar.BlackHoles.Binding.Vacancies.BindingUpperInstallation
import QG.Scalar.BlackHoles.Binding.Vacancies.Radius
import QG.Scalar.Integration.Registered
import QG.Witness.Elementary

/-! Selection of the physical scale table and binding on the elementary
boundary, before the stopped and final identifications are chosen. -/

noncomputable section

namespace QG.Scalar.Binding.PhysicalBindingFactor

open Filter QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open BindingReserveInputs (Data)

variable {c : Constants} {j : ℕ} {C τ : ℝ}

/-- The reserve and both families of vacant patches can be chosen on
the completed boundary, at every sufficiently high common floor. -/
theorem exists_rows (c : Constants) (hC : 0 < C) (hτ : τ ≤ 1 / 2048) :
    ∀ᶠ j : ℕ in atTop, Nonempty (Data (elementaryInputs c).witness radiusCalibration j C τ) :=
  eventually_atTop.mpr (BindingReserveInputs.eventually_data _ _ hC hτ)

variable (D : Data (elementaryInputs c).witness radiusCalibration j C τ)

/-- The actual two shifts on the elementary carrier provide the full
two-sided graph and symmetry fields of the binding factor. -/
def bind : FactorMap (elementaryBoundary c) where
  map := D.binding D.physicalSymmetries
  symmetry := D.equivariant
  forward := (BindingReserveGraph.physical_graph D).1
  backward := (BindingReserveGraph.physical_graph D).2

theorem low (v : completedHilbert.E) :
    let w := (elementaryBoundary c).boundary.fock.number.P (Set.Iic 2) v
    (bind D).map w = w ∧ (bind D).map.symm w = w :=
  BindingReserveGraph.fixes_lowNumber
    (BindingPhysicalChains.inputs D.fixed D.physicalSymmetries D.headApart) v

end QG.Scalar.Binding.PhysicalBindingFactor
