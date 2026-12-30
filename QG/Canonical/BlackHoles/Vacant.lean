import QG.Canonical.BlackHoles.PaddedSort
import QG.Recognition.Readings

/-! Vacancy tests for Theorem 16. The unloaded terminal trial uses the all-default string
of the same tape as the occupied trial. -/

noncomputable section
open scoped Classical

namespace QG.Canonical.PaddedSort
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.RecordTape

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {T : QG.Canonical.BH.IdleLaw.Table B} {R : ℝ} {P : Tape}
    {settings : Finset (Key B)} {lastOld : Fin P.n} {release : Key B → ℕ → Fin P.n}

/-- Detected rejection excludes both the vacant string and every
successfully encoded history on the installed settings. -/
def Layout.rejects (L : Layout T R P settings lastOld release) (a : P.String) : Prop :=
  a ≠ L.defaults ∧ ¬ ∃ s ∈ settings, L.accepts s a

/-- The old occupation digits are zero, the old clock is unidentified,
and `Layout.empty` supplies the empty later digits. Compare the full
unloaded state with that product ket. -/
structure Layout.Vacant (L : Layout T R P settings lastOld release)
    (ρ : State P.H) (δ : ℝ) : Prop where
  oldZero : ∀ j : OldGrid.Early P lastOld, (L.defaults j.1).val = 0
  unidentified : L.identify (L.defaults lastOld) = none
  close : predual ρ (stateAt L.defaults) ≤ δ
  reserved : ∃ a, L.rejects a

variable {L : Layout T R P settings lastOld release} {ρ : State P.H} {δ : ℝ}

theorem Layout.Vacant.not_accepts (h : L.Vacant ρ δ) (s : Key B) :
    ¬ L.accepts s L.defaults := by
  intro accepted
  have identified := accepted.1
  rw [h.unidentified] at identified
  contradiction

theorem Layout.Vacant.read (h : L.Vacant ρ δ) {U : Op P.H} (hU : ‖U‖ ≤ 1) :
    ‖ρ.read U - (stateAt L.defaults).read U‖ ≤ δ := by
  calc
    _ ≤ predual ρ (stateAt L.defaults) := by
      simpa only [one_mul] using
        QG.Recognition.predualBound ρ (stateAt L.defaults) zero_lt_one hU
    _ ≤ δ := h.close

end QG.Canonical.PaddedSort
