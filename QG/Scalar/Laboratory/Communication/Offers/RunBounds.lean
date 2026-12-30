import QG.Scalar.Laboratory.Communication.Offers.StageAllowance
import QG.Scalar.Laboratory.Communication.Controllers.ChargePrice
import QG.Scalar.Laboratory.Controls.LabContact

/-! The common tail for the actual stage tests. These inequalities
are chosen before the programme, offer, date, input and metric. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

set_option autoImplicit false

def transferCost (n : ℕ) := 4 * (10000 * (90 / (n : ℝ)^28))

structure RunBounds (j n : ℕ) (δ : ℝ) : Prop where
  div : 4 ∣ n
  nonneg : 0 ≤ δ
  unit : δ ≤ 1
  width : 2 * physicalS j / (n : ℝ)^4 < δ * window (physicalS j) n
  scale : baseMass j + 1 ≤ (physicalS j)^(0.05 : ℝ)
  cost : 16 * transferCost n ≤ clockProjectionBudget n 32 δ
  small : 4 * transferCost n < 1
  budget : clockProjectionBudget n 32 δ ≤ δ / 2
  tail : 90 / (n : ℝ)^28 ≤ clockProjectionBudget n 32 δ
  long : ∀ s : Program, s.trial = .long → ∀ k : Use, ∀ g : Metric4,
    (∀ p : Four, p.1 ∈ Icc (-1 : ℝ) 4 → ‖p.2‖ ≤ 100 → ∀ i l,
      |g p i l - flat4 i l| ≤ physicalS j ^ (-1 + δ)) →
    if s.early then
      Clearance g (Icc (-1 : ℝ) 4) (offerBox s (physicalS j) n)
        (readBox s (physicalS j) n k) (1/8)
    else Contact g (offerBox s (physicalS j) n) (readBox s (physicalS j) n k) (1/8)

theorem Calendar.runBounds (D : Calendar) :
    ∀ᶠ j : ℕ in atTop, RunBounds j (linkCount (D.stage j)) (D.δ j) := by
  filter_upwards [D.clock_windows, eventually_baseMass_add_one_le,
    D.stage_top.eventually eventually_stage_pilotAllowance,
    QG.Scalar.Laboratory.eventually_long_contact_clearance D.links_top D.tolerance_zero] with j hw hs hp hl
  have hd := D.divisible j
  rw [← D.links j] at hw hl hd
  exact ⟨hd,(D.positive j).le,hw.1,hw.2.1,hs,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hl⟩

end QG.Scalar.Measurements.Laboratory
