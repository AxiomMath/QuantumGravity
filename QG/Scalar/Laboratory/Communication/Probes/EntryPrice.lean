import QG.Scalar.Fields.SplitStress.LabSplitFinite
import QG.Scalar.Laboratory.Communication.Probes.SplitFrame
import QG.Scalar.Laboratory.Communication.Probes.CutPrice

/-! The order-zero bounds used below the moving histories. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress

set_option autoImplicit false

/-- For a chosen set of physical tensor entries the finite and third
graph constants can depend on the width. Only the limiting price B
has to be uniform over all large widths. -/
def EntryPrice {c : Constants} {x : Realized c}
    (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
    {ι : Type} (entry : ι → Index × Index) (R : Smoothing) : Prop :=
  ∃ (B : ℝ) (M K : ℝ → ℝ), 0 ≤ B ∧ (∀ ρ, 0 < ρ → 0 ≤ M ρ) ∧
    (∀ ρ, 0 < ρ → 0 ≤ K ρ) ∧ ∀ (p : SplitFrame) r i,
      CutPrice (x := x) p.ρ B (M p.ρ) (K p.ρ)
        (fun n => labSplitCut V T hVc hTc R p.positive p.posDef n r (entry i).1 (entry i).2)

end QG.Scalar.Measurements.Laboratory
