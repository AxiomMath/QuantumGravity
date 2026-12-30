import QG.Scalar.Laboratory.Communication.Apertures.BandCount
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! The ordinary band read agrees with the original read on the selected column. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Removal Canonical.InstalledSupply
open private labelMark labelMark_eq labelHead labelMark_join from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

/-- The canonical selector already forces the unmarked legs below its own
cutoff, which is at most the low-region edge. -/
theorem bandRead_selected (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j) :
    BandRead x j (D.U v) (D.momentum v) := by
  refine ⟨(D.reads v).1, (D.reads v).2.1, ?_⟩
  intro m
  have hSelect := splitHigh_pull (D.selects (40 + m) v)
  filter_upwards [(D.reads v).2.2 m, hSelect] with p hp hSel
  filter_upwards [hp, hSel] with k hk hSelk
  rw [hk]
  by_cases hLow : ∀ i, k i ∈ lowRegion x
  · rw [ite_eq_left hLow]
  rw [ite_eq_right hLow]
  funext a
  by_cases hp : highSupport c j p
  · let y : Modes (40 + m) := Removal.join (p, fun _ => sc) (k, a)
    have hMark : labelMark c j (labelHead m) y := (labelMark_join m _ _).2 ⟨hp, rfl⟩
    have hNo : ¬ multiplier c j (Fin.append p k) (Fin.append (fun _ => sc) a) := by
      change ¬ multiplier c j y.1 y.2
      rintro ⟨b, hB, hSpin, hBelow, _⟩
      have hEq : labelHead m = b := labelMark_eq hj ⟨hB, hSpin⟩ hBelow hMark
      rw [← hEq] at hBelow
      apply hLow
      intro i
      have hi := hBelow _ (bandHead_tail_not_mem m i)
      change c.length * ‖(Fin.append p k) (Fin.natAdd 40 i)‖ < 1 at hi
      rw [Fin.append_right] at hi
      exact hi.trans_le (le_max_left _ _)
    simp only [splitHigh, hp, ite_true, hSelk, hNo, ite_false, mul_zero, Pi.zero_apply]
  · simp only [splitHigh, hp, ite_false, Pi.zero_apply]

end QG.Scalar.Measurements.Laboratory
