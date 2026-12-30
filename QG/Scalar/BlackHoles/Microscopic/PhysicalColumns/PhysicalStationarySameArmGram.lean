import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPackedInsertion
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLowSlotGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedDetectorUpperCut

/-! The masked same-arm Gram of the original registered stationary coefficients. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationarySameArmGram

open PhysicalStationaryOpening (Family)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalOrderedDetector (registeredStationaryCoefficient_resident_zero_above_entry)
open PhysicalOrderedSameArmGram (coefficient_zero_of_invalid_resident high_low_inner
  high_high_inner_of_body masked_inner_of_overlap)
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key
local notation "coef" => registeredStationaryCoefficient A key G
local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

set_option maxHeartbeats 2000000 in
/-- One cut leaves travelling fields below the entire high body.
The only body Gram used is between distinct original level and digit labels.
On the low range, use the original two-particle digit at each valid slot. -/
theorem sameArmGram (hw : Windows key.val G.bodies.C)
    (hLow : ∀ {m : ℕ} (j : Fin (dimension (O).d m)),
      0 < m → IdleLaw.mass key.val m ≤ IdleLaw.threshold key.val →
      G.bodies.axis m j = PhysicalLowBodyWave.vector B.H key.val x (Nat.pair m j.val))
    {cutoff : ℝ} (hTravel : G.bodies.C * r key.val.1 ^ (-9 / 10 : ℝ) ≤ cutoff)
    (hBand : ∀ {m : ℕ}, m ≤ (O).initial → IdleLaw.threshold key.val < IdleLaw.mass key.val m →
      ∀ t ∈ BodyPlacement.occupiedBands key.val (IdleLaw.mass key.val m) G.bodies.C, cutoff < t)
    (hBody : ∀ {m m' : ℕ} (j : Fin (dimension (O).d m)) (j' : Fin (dimension (O).d m')),
      IdleLaw.threshold key.val < IdleLaw.mass key.val m →
      IdleLaw.threshold key.val < IdleLaw.mass key.val m' → (m,j.val) ≠ (m',j'.val) →
      ∀ (l l' : (O).partnerFrame.Index) (X X' : Space3),
        ⟪restore x 0 X (G.partner.axis m j l), restore x 0 X' (G.partner.axis m' j' l')⟫_ℂ = 0) :
    SameArmGram A key G := by
  intro z z' hne harm S T hS hT u v
  cases z with
  | departed a d =>
    cases z' with
    | resident a' m k => cases harm
    | departed a' d' =>
      cases harm
      exact (hne rfl).elim
  | resident a m k =>
    cases z' with
    | departed a' d' => cases harm
    | resident a' m' k' =>
      cases harm
      have hU := registeredStationaryCoefficient_identity A key G (.resident a m k) u
      have hV := registeredStationaryCoefficient_identity A key G (.resident a m' k') v
      by_cases hValid : 0 < m ∧ k < dimension (O).d m
      swap
      · rw [coefficient_zero_of_invalid_resident G a hValid hU, map_zero, inner_zero_left]
      by_cases hValid' : 0 < m' ∧ k' < dimension (O).d m'
      swap
      · rw [coefficient_zero_of_invalid_resident G a hValid' hV, map_zero, inner_zero_right]
      by_cases hEntry : m ≤ (O).initial
      swap
      · rw [registeredStationaryCoefficient_resident_zero_above_entry A key G u a m k
          (lt_of_not_ge hEntry), map_zero, inner_zero_left]
      by_cases hEntry' : m' ≤ (O).initial
      swap
      · rw [registeredStationaryCoefficient_resident_zero_above_entry A key G v a m' k'
          (lt_of_not_ge hEntry'), map_zero, inner_zero_right]
      let j : Fin (dimension (O).d m) := ⟨k, hValid.2⟩
      let j' : Fin (dimension (O).d m') := ⟨k', hValid'.2⟩
      have hDistinct : (m,j.val) ≠ (m',j'.val) := by
        intro h
        exact hne (congrArg (fun i : ℕ × ℕ => QG.ScalarModel.BH.IdleLaw.Slot.resident a i.1 i.2) h)
      apply masked_inner_of_overlap (P := O) hS hT
      suffices h : ∀ᵐ q ∂polygonMeasure (O).frame.μ,
          ⟪coef (.resident a m k) u q, coef (.resident a m' k') v q⟫_ℂ = 0 from
        h.mono fun _ hq _ _ => hq
      by_cases hm : IdleLaw.threshold key.val < IdleLaw.mass key.val m
      · by_cases hm' : IdleLaw.threshold key.val < IdleLaw.mass key.val m'
        · exact high_high_inner_of_body G a j j' hm hm' hTravel (hBand hEntry hm) (hBand hEntry' hm')
            (hBody j j' hm hm' hDistinct) hU hV
        · exact high_low_inner G hw a hm (le_of_not_gt hm') hU hV
      · by_cases hm' : IdleLaw.threshold key.val < IdleLaw.mass key.val m'
        · filter_upwards [high_low_inner G hw a hm' (le_of_not_gt hm) hV hU] with q hq
          rw [← inner_conj_symm, hq, map_zero]
        · have hl := le_of_not_gt hm
          have hl' := le_of_not_gt hm'
          exact PhysicalLowSlotGram.low_inner G a j j' hValid.1 hValid'.1 hl hl' hDistinct
            (hLow j hValid.1 hl) (hLow j' hValid'.1 hl') hU hV

end QG.Scalar.Microscopic.PhysicalStationarySameArmGram
