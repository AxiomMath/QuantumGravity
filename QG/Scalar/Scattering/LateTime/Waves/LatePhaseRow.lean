import QG.Scalar.Scattering.LateTime.Waves.FieldGap

/-! Outputs after free inversion. Combine all contributions with the
same nominal phase before taking a bound. At fixed occupation the
set of possible phases is finite. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

/-- In a marked correction retain only partitions with a split. -/
abbrev LatePhaseIndex (n : ℕ) (split : Bool) :=
  {p : SignedPhasePartition n // IsSignedPhasePartition p ∧ (split = true → IsSplitPartition p)}

def latePhaseTerm (c : Constants) {n : ℕ} {split : Bool} (t : ℝ)
    (p : LatePhaseIndex n split) (u : Sector n) : Sector n :=
  fun k i => cis (t * splitGap c p.val k) * u k i

/-- The amplitude may vary with the date. D controls the size and
L controls the variation after removal of the nominal phase. -/
def LatePhaseRow (c : Constants) {n : ℕ} (split : Bool) (t D L : ℝ) (v : Sector n) : Prop :=
  ∃ u : LatePhaseIndex n split → Sector n,
    (∀ p i, (∀ k, ‖u p k i‖ ≤ D) ∧ (∀ k, 1 < ‖k‖ → u p k i = 0) ∧
      ∀ k l, ‖u p k i - u p l i‖ ≤ L*‖k-l‖) ∧
    v =ᵐ[volume] ∑ p, latePhaseTerm c t p (u p)

end QG.Scalar.Scattering
