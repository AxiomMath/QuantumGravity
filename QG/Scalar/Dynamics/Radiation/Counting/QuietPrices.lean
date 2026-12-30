import QG.Scalar.Fields.Returns.Laws.Many
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareInstalled
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareOriented

/-! The bounded-count pulse estimates pay the two graph prices needed
for the quiet spectral comparison, including the whole shrinking window. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- One comparison per pulse and bounded signal, selected before the
incident order and vector. This includes b = 0 on the quiet window. -/
def PulseComparisons (w : Field x) (e : Canonical.Background x) : Prop :=
  ∀ {L b}, Tendsto L atTop atTop → BoundedCounts L b →
    ∀ (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) {r : Amp},
    Canonical.ReturnWave e (closingPulse c t z hz) r →
    ∃ γ, ClosingListNormOnCaps w (closingPulse c t z hz) r L b γ ∧
      CappedOrders x L (rareReturnOutgoingActual w (closingPulse c t z hz) L b γ)

/-- Bounded-count specialization of the physical shifted word. -/
def ClosingShift (w : Field x) : Prop :=
  ∀ {L b}, Tendsto L atTop atTop → BoundedCounts L b →
    ∀ {d}, closing c d → ∀ m > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop,
      ShiftedWord x.F.energy (exitRun w d (L n) (b n)) (countScale L b n) m
        (C * (L n)^(m/4))

theorem quietPrices_of_pulses (w : Field x) (e : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hPulse : PulseComparisons w e) (hShift : ClosingShift w)
    (hL : Tendsto L atTop atTop) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    {d : History} (hd : closing c d) :
    ClosingListLowPrices x.F.energy (comovingExit w d L b) L ∧
    ClosingListGlobalPrices x.F.energy (comovingExit w d L b) := by
  have hb := boundedCounts_of_tendsto hs
  have hCap (t : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) :
      CappedOrders x L (comovingExit w (closingPulse c t z hz) L b) := by
    obtain ⟨a,ha⟩ := returnWave_of_closing e _ (closingPulse_closing c t z hz)
    obtain ⟨γ,_,hγ⟩ := hPulse hL hb t z hz ha
    exact hγ.of_phase (fun n => -γ n) (Eventually.of_forall fun _ _ => rfl)
  obtain ⟨cap,whole⟩ := closingList_orders_of_pulses w S hF hL hb hCap (hShift hL hb) hd
  exact closingList_carryPrices_of_caps x.F.energy (freeOrbit x.F c.quantum).positive _ L cap whole

end QG.Scalar.Dynamics.Radiation
