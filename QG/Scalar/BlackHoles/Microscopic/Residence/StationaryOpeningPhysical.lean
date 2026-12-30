import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReadyContact
import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerReflectionBound

/-! Uniform partner comparisons for the actual stationary contacts. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The displayed physical bounds only use a uniform port count and
window constant. They are uniform in the selected comparison contact
and mesh, so the later cofinal choice preserves them. -/
theorem eventually_physicalContacts (C : ℝ) (hC : 1 < C) (pairs : ℕ)
    (q : ℝ) (hq : 0 < q) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ E : Inputs B l.val, E.ports.C ≤ C → E.ports.pairs ≤ pairs →
      (∀ m, PartnerPorts.crosses l.val m → 1 - E.ports.transmission m ≤ r j ^ (-q)) ∧
      PartnerComparison.Close
        (StationaryExterior.data E.contact E.allocation E.partnerDesign E.exterior
          E.partnerClearance E.decay) (entry E.d B) openingTurn (r j ^ n) (r j ^ (-q)) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  filter_upwards [physicalPartnerTransmission_rapid (x := x) (H := B.H)
    (originalPartnerScalarTransmissionRapid F) hC pairs hq,
    StationaryExterior.eventually_close_on_massWindow (x := x) (H := B.H) (F := F)
      hC pairs hq hn openingTurn_shape] with j hcross hclose l hl E hEC hEp
  have hr : 0 < r j := by unfold r; positivity
  have hr₁ : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hm : r j / 3 ≤ l.val.2.1 := by
    rw [← hl]
    have hp : 0 ≤ r l.val.1 := by unfold r; positivity
    linarith only [l.property.2.1.1, hp]
  have ht : r j ^ n ≤ r j ^ ((n : ℝ) + 1) := by
    rw [← Real.rpow_natCast (r j)]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)
  exact ⟨hcross l.val hl E.ports hEC hEp,
    hclose l.val hl hm E.ports hEC hEp E.contact E.allocation E.partnerDesign
      E.exterior E.partnerClearance E.decay (entry E.d B) (r j ^ n) (by positivity) ht⟩

/-- The original rounded layouts pay the exact physical comparison
at every fixed real-time and rapid-error exponent, through any cofinal
choice of meshes and ready contacts. -/
theorem eventually_roundedPhysicalContacts (q : ℝ) (hq : 0 < q) (n : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ {d : Mesh l.val} {L : LivePartnerLayout B.clock.s l.val} {hprice : L.price = d.partner}
        (R : ReadyContact B d L hprice) (U : Entrance B d) (hframe : Real.pi ^ 4 / 4 ≤ d.C)
        (G : StationaryContactData d)
        (decay : ∀ m > 0, Tendsto (fun k : ℕ =>
          ‖visitVacuumMatrix d (stationaryGates G R.allocation F) m ^ k‖) atTop (𝓝 0))
        (T : Terminal B G R.allocation R.exterior),
      let E := R.selectedInputs U hframe G decay T
      (∀ m, PartnerPorts.crosses l.val m → 1 - E.ports.transmission m ≤ r j ^ (-q)) ∧
      PartnerComparison.Close
        (StationaryExterior.data E.contact E.allocation E.partnerDesign E.exterior
          E.partnerClearance E.decay) (entry E.d B) openingTurn (r j ^ n) (r j ^ (-q)) := by
  filter_upwards [eventually_physicalContacts (B := B) (partnerPortWindowConstant 6)
    (partnerPortWindowConstant_gt_one 6) 6 q hq n] with j hj l hl d L hprice R U hframe G decay T
  exact hj l hl (R.selectedInputs U hframe G decay T) le_rfl le_rfl

end QG.Scalar.Microscopic.PhysicalStationaryOpening
