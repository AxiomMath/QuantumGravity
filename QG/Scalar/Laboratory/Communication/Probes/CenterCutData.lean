import QG.Scalar.Fields.SplitStress.LabSplitFinite
import QG.Scalar.Fields.SplitStress.LabSplitOrdered

/-! Assemble the measured split rows from the original finite cuts and an
applied limit on the common fifth graph. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.AppliedStress Fields

set_option autoImplicit false

/-- Use the supplied price and applied limit with the original symmetric,
vacuum-subtracted finite cut at this positive width and metric frame. -/
def measuredSplitRows {c : Constants} {x : Realized c}
    (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
    (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hY : ∀ v s z, Graph (x.D.field z).operator (offset x s v.val) (Y v s z))
    (hV : ∀ z, Graph (x.D.field z).operator x.o (V z))
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) {h : Mat3} (hp : h.PosDef) {B : ℝ}
    (row : Space3 → Index → Index → fifth x →ₗ[ℂ] x.H.E)
    (price : 2 ≤ ρ → ∀ r i j v, ‖row r i j v‖ ≤ B*ρ^(-3:ℤ)*(1+Real.log ρ)^B*weight x v)
    (applied : ∀ r i j v,
      Tendsto (fun n => labSplitCut V T hVc hTc R hρ hp n r i j v) atTop (𝓝 (row r i j v))) :
    SplitRows x R B ρ h where
  frame := labSplitFrame h
  bumps := labSplitBump R
  axes n a := labSplitAxes c h (labSplitBump R n a)
  testShapes n a := ⟨(labSplit_bump R n a).1, (labSplit_bump R n a).2,
    labSplitAxes_localY c hp _⟩
  timeShape := labSplit_timeShape R hρ
  space := labSplitSpace R ρ hρ
  centerShape := labSplit_centerShape R hρ
  centerFormula := labSplit_centerFormula R hρ
  cut := labSplitCut V T hVc hTc R hρ hp
  row := row
  cutSymmetric := labSplitCut_symmetric V T hVc hTc R hρ hp hPair
  diagonal := labSplitCut_diagonal V T hVc hTc R hρ hp hPair hY hV
  price := price
  applied := applied

end QG.Scalar.Measurements.Laboratory
