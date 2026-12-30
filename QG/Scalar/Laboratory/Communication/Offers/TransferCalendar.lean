import QG.Scalar.Laboratory.Communication.Offers.StageCalendar
import QG.Scalar.Laboratory.Communication.Offers.RunningTable

/-! A single stage calendar for transfer, the run bounds, and the scored aperture. -/

noncomputable section

open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x}

theorem exists_transferCalendar (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (hOrders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f) :
    ∃ (A : ∀ k, StageDesign w k) (b : ∀ k, Budget k) (D : Calendar) (C : ℝ),
      (∀ k, (A k).E.a = a ∧ (A k).E.B = S ∧ (A k).E.b = B) ∧
      0 < C ∧ StageLighting.control ≤ C ∧ (∀ k, confined (b k).packet C) ∧
      ∀ᶠ j : ℕ in atTop,
        let k := D.stage j
        RunBounds j (linkCount k) (tolerance k) ∧ (b k).ready j ∧
        ∃ (d : ℕ) (Z : Aperture w j d),
          pricedMesh Z (linkCount k) (graphOrder k) (b k).steps (b k).width ∧
          ((A k).K.Provides (A k).encoding w ha (b k) Z ∧
            (A k).Transferable (b k) j (transferCost (linkCount k))) ∧ Scored Z C := by
  let extra (k : ℕ) (A : StageDesign w k) (b : Budget k) (j : ℕ) :=
    A.Transferable b j (transferCost (linkCount k))
  have hExtra : ∀ᶠ k in atTop, ∀ A : StageDesign w k, ∃ ξ > (0 : ℝ), ∀ b : Budget k,
      b.width ≤ ξ → ∀ᶠ j in atTop, extra k A b j :=
    Eventually.of_forall fun k A => A.eventually_transferable (B := 10000 * pilotTail k)
      (mul_pos (by norm_num) (pilotTail_pos k))
  obtain ⟨A, b, D, hA, hCalendar⟩ := exists_stageCalendar w a S B hx hF hOrders ha extra hExtra
  obtain ⟨C₀, hC₀, hPacket⟩ := QG.Scalar.Laboratory.packetEnvelopes_confined
  let C := max C₀ StageLighting.control
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨A, b, D, C, hA, hC, le_max_right _ _, ?_, ?_⟩
  · intro k i
    obtain ⟨hSupport, hMoment⟩ := hPacket (b k).width (b k).pos i
    exact ⟨hSupport.trans (Metric.ball_subset_ball (le_max_left _ _)), hMoment.trans (le_max_left _ _)⟩
  · filter_upwards [D.runBounds, hCalendar C hC] with j hj hData
    exact ⟨hj, hData⟩

end QG.Scalar.Measurements.Laboratory
