import QG.Scalar.Laboratory.Communication.Offers.ControlBounds
import QG.Scalar.Laboratory.Communication.Offers.PresetTable

/-! The installed main and trial grids in the geometric clauses of the run and calibrations. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Canonical.Timing
open StageTemplates (library)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {n j : ℕ} {S C : ℝ}

theorem main_grid_clauses (E : Equipment w S n) (install : Program → State x.H)
    (hC : StageLighting.control ≤ C) (s : Program) :
    let T := E.apparatus install
    let R := Lab.wiring T S n
    let Q := E.grid install s
    joins R s n ∧
      (separate (R.origin s) (R.stage s) ∧ ∀ k, separate (R.stage s) (R.port s k)) ∧
      Q.last = T.output s ∧ marked T S n s Q ∧
      (stencil Q R T.shapes s S C ∧ library.grid T S n s Q) ∧
      lighting Q s S C (T.label s) (T.switch s) ∧
      printedTimes Q.endRead s S n (T.label s + 1) (commands s S n) (T.triggers s) := by
  obtain ⟨hLast, hGrid, hMarked, hStencil, hLight⟩ := E.geometry install s
  exact ⟨StageLayout.joins s, ⟨StageLayout.origin_stage_separate E.hn s, StageLayout.stage_port_separate s⟩,
    hLast, hMarked, ⟨stencil_control_mono StageLighting.control_pos.le hC hStencil, hGrid⟩,
    lighting_control_mono hC hLight, E.printed install s⟩

theorem trial_grid_clauses (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (hC : StageLighting.control ≤ C) (z : Check) :
    let S := physicalS j
    let T := E.apparatus install
    let R := Lab.wiring T S n
    let J := StageLayout.side (n := n) (z.site.trial == .sender)
    let Q := E.trialGrid z
    (z.port = .paired →
      located T.shapes J (c.length • z.centre S n false) (c.length * cell S n) ∧
      library.working T.shapes J (c.length • z.centre S n false) (c.length * cell S n) ∧
      separate J (R.stage z.site) ∧
      (z.site.trial = .receiver → ∀ u, u.trial = .writer → R.origin u = J)) ∧
    trialLighting T z S n C Q (PresetTable.means E install (.inr z)) ∧
    trialCells T library z J Q S n := by
  obtain ⟨hLight, hCells⟩ := E.trial_geometry install z
  refine ⟨?_, trialLighting_control_mono StageLighting.control_pos.le hC hLight, hCells⟩
  intro hz
  obtain ⟨hLocated, hWorking, hSeparate⟩ := StagePlacement.paired_side_placement E.hd E.hn z hz
  exact ⟨hLocated, hWorking, hSeparate, StageLayout.receiver_side z⟩

end QG.Scalar.Measurements.Laboratory.Equipment
