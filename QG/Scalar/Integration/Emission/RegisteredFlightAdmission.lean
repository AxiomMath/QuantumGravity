import QG.Scalar.Integration.Emission.RegisteredFlightCapacity
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedMenu

/-! The ordered span and its measured tests at the stopped price of
the original flight. The common pair pays for the entire occupied
entrance, before the response, field or mixer is chosen. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.BH (oldEntropy sourceEnd mf atExhaustion)
open QG.Scalar.Microscopic.PhysicalArrival (retainedFraction)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (StageDesign OriginalMenu)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar frames)
open QG.Scalar.Evaporation.TerminalAdmission (admissionSize admissionSize_pos exhaustionCost
  exhaustionCost_nonneg log_le_of_admitted)
open RegisteredClockBlocks (LineFlights)
open RawCopies (initialIndex)
open private mesh_half from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAdmission

set_option autoImplicit false
set_option maxHeartbeats 420000

universe u

variable {c : Constants} {x : Realized c} {σ : Schedule} {J : ℝ}

/-- The entropy coefficient used to count the admitted basis only
needs the pair and the barrier. -/
theorem exhaustionCost_pair (pair : Canonical.BH.Pair J) (F : Barrier)
    (hσ : sigmaRate F ≤ 0.0036) : exhaustionCost F < 9/10 := by
  have hmf := Barriers.mf_pos pair false
  have hbase : 0 ≤ 1 - 600 * alpha F := by linarith only [Barriers.alpha_mesh_lt F]
  have hret : atExhaustion pair F false = mf pair false * retainedFraction F := by
    unfold Canonical.BH.atExhaustion Canonical.BH.muLaw Canonical.BH.sourceEnd retainedFraction
    rw [show mf pair false ^ 3 - 3 * alpha F * (200 * mf pair false ^ 3) =
      mf pair false ^ 3 * (1 - 600 * alpha F) by ring,
      Real.mul_rpow (pow_nonneg hmf.le 3) hbase, ← Real.rpow_natCast_mul hmf.le]
    norm_num
  have hcost : oldEntropy pair F false (sourceEnd pair false) =
      exhaustionCost F * mf pair false ^ 2 := by
    rw [Canonical.BH.oldEntropy, min_self]
    change _ * (_ - atExhaustion pair F false ^ 2) = _
    rw [hret, exhaustionCost]
    ring
  have h := (Barriers.oldEntropy_at_exhaustion_mesh pair F false hσ).1
  rw [hcost] at h
  have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31/32)
    (Barriers.mf_bounds pair false).1.le 2
  linarith only [h, mul_le_mul_of_nonneg_left hm (exhaustionCost_nonneg F)]

variable {P : LineFlights x σ} {t : P.Live} {k : ℕ} {d : Mesh t.val}

theorem flight_admission_bound (pair : Canonical.BH.Pair J) (hσ : sigmaRate P.F ≤ 0.0036)
    (t : P.Live) (k : ℕ) : (admissionSize P.F k t.val : ℝ) ≤ Real.exp (t.val.2.1 ^ 2) := by
  have hmass : 0 ≤ t.val.2.1 :=
    (mul_nonneg (by norm_num) (by unfold r; positivity)).trans (P.band t).1
  have hp : prompt (tag t.val) ∈ Icc 0 (1/16) :=
    ⟨le_min t.property.1.2.2.1 (by norm_num), min_le_right _ _⟩
  have hM : 0 ≤ M (tag t.val) := mul_nonneg hmass (by linarith only [hp.2])
  have hM' : M (tag t.val) ≤ t.val.2.1 :=
    mul_le_of_le_one_right hmass (sub_le_self _ hp.1)
  apply (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (admissionSize_pos P.F k t.val))).mp
  exact (log_le_of_admitted (admissionSize_pos P.F k t.val) le_rfl).trans
    ((mul_le_of_le_one_left (sq_nonneg _) (by
      linarith only [exhaustionCost_pair pair P.F hσ, mesh_half k])).trans
        (pow_le_pow_left₀ hM hM' 2))

/-- The whole signed menu on the original grid. Its finite tests use every mixer up to and
including the stopped initial level. -/
structure FlightMenu (P : LineFlights x σ) (t : P.Live) (k : ℕ) (d : Mesh t.val) where
  orient : ℕ
  positive : 0 < orient
  admitted : orient ≤ admissionSize P.F k t.val
  rotate : Mat3 → Unitary (Dits orient) (Dits orient)
  action : ∀ g h, spinFrame g → spinFrame h → rotate (g * h) = (rotate h).trans (rotate g)
  spin : ∀ v w, ∃ p ∈ Driven.degree ⌊r t.val.1 ^ 2⌋₊,
    ∀ g, spinFrame g → p g = ⟪v, rotate g w⟫_ℂ
  fibre : QG.Scalar.Evaporation.ClockTest → Hilbert
  Supplement : Type u
  [finiteSupplement : Fintype Supplement]
  menu : OriginalMenu (fun m : Finset.range (initialIndex d P.stopped + 1) => dimension d m.val)
    (r t.val.1) frameHaar fibre Supplement
  accuracy : 3 ≤ menu.accuracy
  width : ℕ
  size : (Fintype.card Supplement : ℝ≥0∞) ≤ ENNReal.ofReal (r t.val.1) ^ width
  cost : ∀ a, menu.budget a ≤ QG.Scalar.Evaporation.selectionAllowance (ENNReal.ofReal (r t.val.1)) width menu.accuracy

attribute [instance] FlightMenu.finiteSupplement

namespace FlightMenu

variable (U : FlightMenu.{u} P t k d)
    (rank : (admissionSize P.F k t.val : ℝ) ≤ Real.exp (t.val.2.1 ^ 2))
    (cap : t.val.2.1 ^ 2 + 1/16 * r t.val.1 ^ 2 ≤
      d.rate * mass t.val (initialIndex d P.stopped) ^ 2)

local notation "i₀" => initialIndex d P.stopped

include rank cap in
theorem fits : U.orient ≤ dimension d i₀ := by
  refine U.admitted.trans (Nat.le_floor ?_)
  exact rank.trans (Real.exp_le_exp.mpr ((le_add_of_nonneg_right (by positivity)).trans cap))

/-- The ordered inclusion of every admitted digit in the original
entry level. Proofs of the two numerical bounds do not affect it. -/
def enter : Iso (Dits U.orient) (Dits (dimension d i₀)) :=
  Records.labelIso ⟨Fin.castLE (U.fits rank cap), Fin.castLE_injective (U.fits rank cap)⟩

def frame : Canonical.BH.IdleLaw.Frames t.val U.orient (dimension d i₀) :=
  frames t.val U.rotate U.action U.spin (U.enter rank cap)

end FlightMenu

end QG.Scalar.Integration.RegisteredEmission
