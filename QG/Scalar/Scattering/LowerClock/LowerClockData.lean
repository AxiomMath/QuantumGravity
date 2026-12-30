import QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
import QG.Scalar.Scattering.LowerClock.LowerClockSpliceFlow
import QG.Scalar.Scattering.PhaseSpace.ActiveBandPartition
import QG.Scalar.Scattering.PairComparison.PairBandSupport
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint

/-! The two exact lower flows and their common total carrier, on the
installed signed collision realization. -/

noncomputable section
open Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem lowerClock_width_valid (n : ℕ) :
    LogMass.WidthValid (some ((2 : ℝ)^(-(n : ℝ)))) := by
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n))⟩

/-- The actual total log-mass carrier with the required width at each
occupation, including both sectors below two. -/
def lowerClockCarrier {c : Constants} (x : Realized c) (ϑ : LogMass.Cutoff) :
    LogMass.Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))) :=
  occupationRadialCarrier x ϑ _ lowerClock_width_valid

theorem lowerClockCarrier_skew {c : Constants} (x : Realized c) (ϑ : LogMass.Cutoff) :
    star (lowerClockCarrier x ϑ).op = -(lowerClockCarrier x ϑ).op :=
  occupationRadialCarrier_adjoint x ϑ _ lowerClock_width_valid

namespace FullCollisionCoreBounds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Construct the canonical lower data on a common positive interval
using the prescribed dyadic bands and the same signed generator. -/
theorem exists_lowerClockData (h : FullCollisionCoreBounds p A) (ϑ : LogMass.Cutoff)
    (hrows : LowerOrdinaryRows h.fullSignedPackets A) (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E,
      Nonempty (LowerClock.Data h.fullSignedPackets A ϑ canonicalActiveBands B) := by
  let T := lowerClockCarrier h.fullSignedRealization ϑ
  obtain ⟨E, hE, hF⟩ := h.exists_lowerClockInsertion T
    (lowerClockCarrier_skew h.fullSignedRealization ϑ) canonicalActiveBands hrows hr
  refine ⟨min E (c.mass/2), lt_min hE (by positivity [planck_pos c]), ?_⟩
  intro B hB
  have hsmall := hB.2.trans (min_le_right E (c.mass/2))
  obtain ⟨F, hF⟩ := hF B ⟨hB.1,hB.2.trans (min_le_left E _)⟩
  exact ⟨{
    offPoles := activeBands_offPairPoles h.fullSignedPackets
    total := T
    shifts := hardShiftData c hB.1 hsmall
    shift := hardShiftGatedFlow hB.1 hsmall
    insert := F
    displaced := hardShiftGatedFlow_entries hB.1 hsmall
    lifted := hF }⟩

end FullCollisionCoreBounds
end QG.Scalar.Scattering
