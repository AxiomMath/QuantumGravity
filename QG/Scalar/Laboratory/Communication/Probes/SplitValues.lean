import QG.Scalar.Fields.SplitStress.LabSplitStone
import QG.Scalar.Fields.SplitStress.LabSplitPairCut

/-! The two types of graph values in the flat cut, on the same input.
Only the symmetrized and vacuum-subtracted terms with at least one
quadratic Wick leg enter the additional estimate. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral
open Canonical.AppliedStress (fifth weight)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {H : Hilbert} {a : Shear c} {S : Sectors H} {b : WhiteBasis}

/-- Graph values in the cut coordinates before physical identification. -/
structure SplitValues (a : Shear c) (S : Sectors H) (b : WhiteBasis) (v : H.E) where
  linear : Label → H.E
  wick : Label → H.E
  ordinary : ∀ z, Graph (generators a S b (amplitude c.hbar z)).2.operator v (linear z)
  quadratic : ∀ z, Graph ((a.form (shift (amplitude c.hbar z))).quadraticPart.stoneSpectrum S b).operator
    v (wick z)

namespace SplitValues

variable {u v : H.E} (U : SplitValues a S b u) (V : SplitValues a S b v)

/-- The two cross terms and one double Wick term, with the physical sign. -/
def correction (z w : Label) : ℂ :=
  (1 / (c.hbar : ℂ))^2 * ⟪U.wick z, V.wick w⟫_ℂ -
    (1 / (c.hbar : ℂ)) * (⟪U.linear z, V.wick w⟫_ℂ + ⟪U.wick z, V.linear w⟫_ℂ)

/-- Subtract the vacuum Gram with the same overlap, on both orientations. -/
def residual (O : SplitValues a S b S.vac) (m : ℂ) (z w : Label) : ℂ :=
  (1/2 : ℂ) * ((U.correction V z w - O.correction O z w * m) +
    (U.correction V w z - O.correction O w z * m))

theorem exists_values {y : H.E} (h : Graph ((S.fock c.hbar).energy.power 1) v y)
    (a : Shear c) (b : WhiteBasis) :
    ∃ V : SplitValues a S b v, ∀ z,
      Graph (a.field S b z).operator v (V.linear z - (1 / c.hbar) • V.wick z) := by
  choose L W hL hW hFull using fun z =>
    labSplitStone_graph a S b (S.energyScale c.quantum) z h
  exact ⟨⟨L,W,hL,hW⟩, hFull⟩

end SplitValues
end QG.Scalar.Measurements.Laboratory
