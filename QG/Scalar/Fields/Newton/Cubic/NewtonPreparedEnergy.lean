import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Fields.Newton.Cubic.NewtonOneWait

/-! The prepared Newton pulse in the comoving free-energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The incident dilation and cut Weyl followed by the regular map, radial map,
and inverse Fock dilation. -/
def newtonPrepared (F : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (L : ℝ) (z : Label) : Unitary x.H x.H :=
  ((((S.scaling L).trans (A.W S B (L • dilate L (amplitude c.hbar z)))).trans
    F.regular).trans F.radial).trans (x.F.scaling L).symm

theorem newton_prepared_eq_comoving {F : Factors x} (hF : Assigned x F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (L : ℝ) (z : Label) :
    newtonPrepared F A S B L z =
      (newtonUnplaced F A S B L z).trans (x.energyMap.trans (x.F.scaling L).symm) := by
  rw [hF.1]
  apply LinearIsometryEquiv.ext
  intro v
  simp only [newtonPrepared, newtonUnplaced, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- The comoving dilation transports the centered physical graph to the free
graph, multiplying its graph value by `L` and its center by the same factor. -/
theorem newton_prepared_energy_graph {F : Factors x} (hF : Assigned x F)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hFree : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (z : Label) (v r : x.H.E) (d : ℝ) :
    let P := newtonUnplaced F A S B L z
    let Q := newtonPrepared F A S B L z
    Graph x.D.energy.operator (P v) (P r + (L * d) • P v) ↔
      Graph x.F.energy.operator (Q v) (L • Q r + (L ^ 2 * d) • Q v) := by
  intro P Q
  let U := x.energyMap.trans (x.F.scaling L).symm
  have hApply (u : x.H.E) : U (P u) = Q u :=
    congrArg (fun T : Unitary x.H x.H => T u)
      (newton_prepared_eq_comoving hF A S B L z).symm
  have hSmul (a : ℝ) (u : x.H.E) : U (a • u) = a • U u :=
    (U.toLinearEquiv.restrictScalars ℝ).map_smul a u
  have hScale : U (L • (P r + (L * d) • P v)) = L • Q r + (L ^ 2 * d) • Q v := by
    have hCenter : L * (L * d) = L ^ 2 * d := by ring
    simp only [smul_add, smul_smul, hCenter, map_add, hSmul, hApply]
  have hGraph := (newton_comoving_energy_graph S hFree hL
    (P v) (P r + (L * d) • P v)).symm
  change _ ↔ Graph x.F.energy.operator (U (P v)) (U (L • (P r + (L * d) • P v))) at hGraph
  simpa only [hApply, hScale] using hGraph

end QG.Scalar.Fields
