import QG.Scalar.Laboratory.Dials.DialCircleDrive
import QG.Scalar.Laboratory.Dials.LabCircleWeight

/-! The main and calibration presets share one addressed dial drive. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Laboratory
open ScalarModel Boson QG.Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step)

local instance : Finite Preset := Fields.preset_finite

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : Preset → OscFrame w ι} {D : ∀ s, Ordinary (A s)} {S₀ ε : ℝ}
  {y : Preset → Means ι} {g : Preset → List (Step ι)} {t : Preset → List (ℝ × ℝ)}

/-- At every sufficiently large common cutoff, any supplied addressed
dial bank with the scalar-sign law realizes all main and calibration
programs on their own blocks of the same bounded drive. -/
theorem labPresetDrive_eventually (C : ∀ s, Circle (D s) S₀ ε (y s) (g s) (t s))
    (hε : 0 < ε) (S : Sectors x.H)
    (hSign : x.θ.boundary.symmetry.sign = S.sign)
    (hMate : x.θ.boundary.symmetry.mate = S.mate) :
    ∀ᶠ r in atTop, ∀ B : DialBank x r,
      Function.Commute (dialPresetMatrix B (fun s => (C s).entry)) S.sign →
      ∃ d : Op x.H, conjugateRows B d ∧ ∀ s, blockClock B (C s) d s := by
  have hw : ∀ᶠ r in atTop, ∀ s, 1 - ε ≤ (C s).weight r ∧ 0 < (C s).weight r :=
    Filter.eventually_all.mpr (fun s => labCircle_eventually_weight (C s) hε)
  filter_upwards [hw] with r h B hRows
  obtain ⟨d, hd, hAct⟩ := exists_reflectedPresetDial B S (fun s => (C s).entry)
    (fun s => circle_entry_adjoint (C s)) hSign hMate hRows
  exact ⟨d, hd, fun s => ⟨(h s).1, (h s).2, hAct s⟩⟩

end QG.Scalar.Laboratory
