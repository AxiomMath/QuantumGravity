import QG.Scalar.Integration.Operations.LabSchedule
import QG.Scalar.Laboratory.Controls.CarrierProperClocks
import QG.Scalar.Laboratory.Controls.LabDiagonal

/-! Install the two carrier clocks on the selected common calendar. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration
namespace LabCalendar

open ScalarModel ScalarModel.Lab Canonical.AppliedStress Canonical.Timing

/-- Use the laboratory diagonal for one calendar at the original dyadic
levels. The same link count is used by the main and calibration presets. -/
theorem existsSlow (ready : ℕ → ℕ → Prop)
    (hready : ∀ k, ∀ᶠ j in atTop, ready j k) :
    ∃ C : LabCalendar, C.level = id ∧ Tendsto C.links atTop atTop ∧
      subpower atTop C.span (fun j => (C.links j : ℝ)) 0 ∧
      Tendsto (fun j => (C.quarter j : ℝ)⁻¹) atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, ready j (C.quarter j - 1) := by
  obtain ⟨k, hlinks, _, _, hslow, htolerance, htests⟩ := QG.Scalar.Laboratory.exists_labDiagonal ready hready
  let C : LabCalendar := ⟨id, fun j => k j + 1, fun j => Nat.succ_pos (k j)⟩
  exact ⟨C, rfl, hlinks, hslow, htolerance, htests.mono fun j hj => by
    simpa only [C, Nat.add_sub_cancel] using hj⟩

/-- Readiness of the laboratory diagonal holds at both adjacent stages
of the selected common physical-radius schedule. -/
theorem readyAtAdjacentStages (C : LabCalendar) {A : ScheduleInputs}
    (S : StageSchedule A) {ready : ℕ → ℕ → Prop}
    (hready : ∀ᶠ j in atTop, ready j (C.quarter j - 1)) :
    ∀ᶠ r in atTop, ready (S.index r) (C.quarter (S.index r) - 1) ∧
      ready (S.index r + 1) (C.quarter (S.index r + 1) - 1) := by
  exact (S.indexTop.eventually hready).and
    (((tendsto_add_atTop_nat 1).comp S.indexTop).eventually hready)

/-- The slab metric margin for the two clocks holds eventually on both
adjacent stages at any fixed exponent below one. -/
theorem carrierMarginAtAdjacentStages (C : LabCalendar) (hlevel : Tendsto C.level atTop atTop)
    {A : ScheduleInputs} (S : StageSchedule A) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ r in atTop, (C.span (S.index r)) ^ (-1 + δ) ≤ 3/4 ∧
      (C.span (S.index r + 1)) ^ (-1 + δ) ≤ 3/4 := by
  have hspan : Tendsto C.span atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hlevel
  have hlimit : Tendsto (fun j => (C.span j) ^ (-1 + δ)) atTop (𝓝 0) := by
    rw [show -1 + δ = -(1 - δ) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp hspan
  have hmargin := hlimit.eventually_le_const (by norm_num : (0 : ℝ) < 3/4)
  exact (S.indexTop.eventually hmargin).and
    (((tendsto_add_atTop_nat 1).comp S.indexTop).eventually hmargin)

/-- The offer comes from the same stage and link count in either preset. -/
def offeredTime (C : LabCalendar) (j : ℕ) (direct : Bool) : Preset → ℝ
  | .inl s => offer s (C.span j) (C.links j)
  | .inr z => z.whenOffered (C.span j) (C.links j) direct

/-- The whole tolerated opening window fits both original carrier histories. -/
theorem openingMargins (C : LabCalendar) (j : ℕ) (direct : Bool) (preset : Preset) {t : ℝ}
    (ht : |t - C.offeredTime j direct preset| ≤ 0.01 * cell (C.span j) (C.links j)) :
    cell (C.span j) (C.links j) ≤ t + C.span j ∧ t ≤ 3 * C.span j := by
  cases preset with
  | inl s => exact QG.Scalar.Laboratory.main_opening_clockBounds s (C.span_pos j) (C.links_ge j) ht
  | inr z => exact QG.Scalar.Laboratory.calibration_opening_clockBounds z direct (C.span_pos j) (C.links_ge j) ht

/-- Use the common cell and scale at the actual opening on each side of
one carrier history, for either main or calibration offers. -/
theorem carrierClocks (C : LabCalendar) (j : ℕ) (direct : Bool) (preset : Preset)
    {c : Constants} (R : Smoothing) {t Q B δ : ℝ} {u v : CarrierData} {Z Z' : ℝ → Development}
    (ht : |t - C.offeredTime j direct preset| ≤ 0.01 * cell (C.span j) (C.links j))
    (hε : (C.span j) ^ (-1 + δ) ≤ 3/4)
    (h : Canonical.CarrierEstimates c (C.span j) Q B δ (t/C.span j) u v Z Z')
    (hBefore : ∀ θ, ContinuousOn (fun p : Four => (Z θ).1 p 0 0) {p | p.1 ∈ Icc (-2 : ℝ) 5})
    (hAfter : ∀ θ, ContinuousOn (fun p : Four => (Z' θ).1 p 0 0) {p | p.1 ∈ Icc (t/C.span j) 5}) :
    let b := C.span j*c.length
    let d := cell (C.span j) (C.links j)*c.length
    ∀ θ,
      (∀ p : Four, p.1 ∈ Icc (-b) (t*c.length) →
        Nonempty (Clock R (Icc (-b) (t*c.length)) d (fun q => (Z θ).1 (b⁻¹ • q)) p)) ∧
      (∀ p : Four, p.1 ∈ Icc (t*c.length) (4*b) →
        Nonempty (Clock R (Icc (t*c.length) (4*b)) d (fun q => (Z' θ).1 (b⁻¹ • q)) p)) :=
  QG.Scalar.Laboratory.carrier_proper_clocks R (C.span_pos j) ((by decide : (0 : ℕ) < 4).trans_le (C.links_ge j))
    (C.openingMargins j direct preset ht).1 (C.openingMargins j direct preset ht).2 hε h hBefore hAfter

end LabCalendar
end QG.Scalar.Integration
