import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRoundedCode
import QG.Scalar.BlackHoles.Microscopic.Partners.PortProfile

/-! The grid price of the physical reserve is the price of the same
rounded layout used at a live setting. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PartnerPorts

namespace QG.Scalar.Microscopic.LivePartnerLayout

variable {S : Schedule} {s : IdleLaw.Setting} (L : LivePartnerLayout S s)

/-- The physical grid used by the six-pair reserve at this live key. -/
def integers : PartnerPortIntegers s := roundedPartnerPortIntegers L.radius L.spacingPositive L.grid

theorem scales : PartnerPortScales L.integers := roundedPartnerPortScales L.radius L.spacingPositive L.grid

/-- The common charge of all sign and angular words at this key. -/
def price : ℝ := mass s (partnerPortGridPrice L.integers.band 6)

theorem price_bounds : L.price ∈ Ioc (0 : ℝ) ((partnerPortGridPrice 1 6 : ℝ) * bandScale s) := by
  have hg : 0 < partnerPortGridPrice 1 6 := by decide
  have hb : 0 < bandScale s := by unfold bandScale r; positivity
  have h := partnerPortGridPrice_band L.integers L.scales 6
  exact ⟨(mul_pos (Nat.cast_pos.mpr hg) (half_pos hb)).trans_le h.1, h.2⟩

/-- Fix the port profile and the reserve price on the same physical
mesh. The remaining scalar parameters are exactly those of the
canonical stationary mesh. -/
def stationaryOpeningMesh (I : Finset ModeIndex) (low high x₀ rate ε C A : ℝ)
    (h : Driven.completeLines I ∧ 0 < low ∧ low < high ∧ x₀ ∈ Ioo 0 (1/2) ∧
      rate ∈ Ioo 0 (4 * Real.pi) ∧ ε ∈ Ioo 0 (1/4) ∧ 1 < C ∧ 8 * Real.pi + 2 < A)
    (hC : (partnerPortGridPrice 1 6 : ℝ) ≤ C) : Mesh s :=
  stationaryMesh s I low high x₀ rate ε C A L.price
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2,
      L.price_bounds.1,L.price_bounds.2.trans (mul_le_mul_of_nonneg_right hC (by unfold bandScale r; positivity))⟩

end QG.Scalar.Microscopic.LivePartnerLayout
