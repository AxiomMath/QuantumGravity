import QG.Canonical.BlackHoles.PartnerPorts

/-! Volume V · The post-combination height covers the taper and the listed ports. -/

namespace QG.Canonical.TravelHeight

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.BH.IdleLaw

/-- The post-combination height includes the taper and every listed port
from an above-threshold origin through the initial level. -/
def Covers {s : ScalarModel.BH.IdleLaw.Setting} (d : Mesh s) (initial : ℕ) (χ : ℝ → ℝ) (C : ℝ) : Prop :=
  tsupport χ ⊆ Set.Iic (C * r s.1 ^ (-9/10 : ℝ)) ∧
    ∀ m ≤ initial, threshold s < mass s m → ∀ k : Bin, listed d m k →
      PartnerPorts.portBand d k.2 ⊆ Set.Iic (C * r s.1 ^ (-9/10 : ℝ))

end QG.Canonical.TravelHeight
