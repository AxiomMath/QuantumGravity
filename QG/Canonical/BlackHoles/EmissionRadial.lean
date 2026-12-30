import QG.Canonical.BlackHoles.PolygonView

/-! Volume V · Radial and shape range on a carrier slot. -/

noncomputable section

open MeasureTheory

namespace QG.Canonical.EmissionRadial

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : PolygonView.Chart s μ shape} {p : Packed s}

def slotWave (M : PolygonView.Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (j : Fin p.n) (ζ : ℝ) (y : Shape41) : ℂ :=
  match z with
  | .resident axis _ _ => M.liveWave axis e (p.key j) ζ y
  | .departed axis date => clockLeave d date ζ * p.key j ζ * M.spent axis e date y

/-- At fixed external coordinates the coefficients span the four signed
carrier profiles and their time reversals. The time reversal conjugates the
whole slot wave, including the departure phase. -/
def InRange (M : PolygonView.Shapes A p) (d : Mesh s) (z : ScalarModel.BH.IdleLaw.Slot)
    (f : ℝ → Shape41 → ℂ) : Prop :=
  ∃ forward reverse : PartnerFrame.Signs × Fin p.n → ℂ,
    ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
      f ζ y = (∑ j, forward j * slotWave M d z j.1 j.2 ζ y) +
        ∑ j, reverse j * A.timeReverse (slotWave M d z j.1 j.2 ζ) y

end QG.Canonical.EmissionRadial
