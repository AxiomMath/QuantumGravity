import QG.Scalar.Laboratory.Controls.MainPilotGrid
import QG.Scalar.Laboratory.Controls.TripleScreenedPilot

/-! The three-preset allocation for all certified main pilot grids. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

/-- The twelve marked head balls at their maintained packing coordinates. -/
def tripleMainHeadPacking : PilotHeadPacking triplePatternLibrary where
  center := tripleHeadCenter
  radius := tripleHeadRadius
  positive h := (tripleHeadBall h).1
  small h := (tripleHeadBall h).2.1
  support h := (tripleHeadBall h).2.2
  separated := tripleHeadBalls_pairwise

/-- Give the source, terminal, and relay banks distinct presets. -/
def tripleMainPilotPreset {n : ℕ} : MainPilotSite n → Fin 3
  | .source => 0
  | .terminal => 1
  | .relay _ => 2

theorem tripleMainPilotPreset_spacing {c : Constants} {s : Program} {S : ℝ} {n : ℕ}
    (hd : 0 < c.length * cell S n) :
    MainPilotSpacing c s S (tripleMainPilotPreset (n := n)) := by
  by_cases hLong : s.trial = .long ∨ s.trial = .writer
  · have hFold (u : MainPilotSite n) :
        mainPilotPreset u = if tripleMainPilotPreset u = 2 then 1 else 0 := by cases u <;> rfl
    intro u v hn
    rcases mainPilotPreset_spacing hLong hd hn with ⟨hCenter, hPreset⟩ | hGap
    · exact Or.inl ⟨hCenter, fun he => hPreset (by rw [hFold u, hFold v, he])⟩
    · exact Or.inr hGap
  · have hn : 0 < n := by
      by_contra! hz
      have hn0 : n = 0 := by omega
      simp [hn0, cell, link] at hd
    have hs : s.trial = .sender ∨ s.trial = .receiver := by
      cases hp : s.trial <;> simp_all
    obtain ⟨j, hSource, hTerminal⟩ :
        ∃ j : Fin (n + 1),
          MainPilotSite.center c s S (.source : MainPilotSite n) =
            MainPilotSite.center c s S (.relay j) ∧
          MainPilotSite.center c s S (.terminal : MainPilotSite n) =
            MainPilotSite.center c s S (.relay j) := by
      rcases hs with hs | hs
      · refine ⟨0, ?_, ?_⟩
        · simp [MainPilotSite.center, sourcePoint, gridPoint, hs]
        · simp [MainPilotSite.center, readPoint, gridPoint, hs]
      · refine ⟨Fin.last n, ?_, ?_⟩
        · rw [relay_center_last c S hn]
          simp [MainPilotSite.center, sourcePoint, hs]
        · rw [relay_center_last c S hn]
          simp [MainPilotSite.center, readPoint, hs]
    let sep (u v : MainPilotSite n) :=
      (u.center c s S = v.center c s S ∧ tripleMainPilotPreset u ≠ tripleMainPilotPreset v) ∨
        10 * (c.length * cell S n) ≤ dist (u.center c s S) (v.center c s S)
    have symm {u v} (h : sep u v) : sep v u := by
      rcases h with ⟨he, hp⟩ | hd
      · exact Or.inl ⟨he.symm, Ne.symm hp⟩
      · exact Or.inr (by rw [dist_comm]; exact hd)
    have hEndRelay (v : MainPilotSite n) (i : Fin (n + 1))
        (hv : v.center c s S = MainPilotSite.center c s S (.relay j))
        (hp : tripleMainPilotPreset v ≠ 2) : sep v (.relay i) := by
      by_cases he : j = i
      · exact Or.inl ⟨he ▸ hv, hp⟩
      · exact Or.inr (by rw [hv]; exact relay_gap hd he)
    have hST : sep .source .terminal :=
      Or.inl ⟨hSource.trans hTerminal.symm, (by decide : (0 : Fin 3) ≠ 1)⟩
    intro u v huv
    change sep u v
    cases u with
    | source =>
      cases v with
      | source => exact (huv rfl).elim
      | terminal => exact hST
      | relay i => exact hEndRelay .source i hSource (by decide : (0 : Fin 3) ≠ 2)
    | terminal =>
      cases v with
      | source => exact symm hST
      | terminal => exact (huv rfl).elim
      | relay i => exact hEndRelay .terminal i hTerminal (by decide : (1 : Fin 3) ≠ 2)
    | relay i =>
      cases v with
      | source => exact symm (hEndRelay .source i hSource (by decide : (0 : Fin 3) ≠ 2))
      | terminal => exact symm (hEndRelay .terminal i hTerminal (by decide : (1 : Fin 3) ≠ 2))
      | relay k => exact Or.inr (relay_gap hd (fun he => huv (congrArg MainPilotSite.relay he)))

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {T : Installation w ι} {s : Program} {S : ℝ} {n : ℕ}

/-- The three-preset installation yields the library grid and the complete
simultaneous marking, with working clearance as the shared geometric premise. -/
theorem MainPilotLayout.triple_grid_marked (L : MainPilotLayout T s n)
    (hPlacement : ∀ v j, Dilated (T.shapes (L.pilot v j))
      (triplePatternLibrary.pattern (triplePilotIndex (tripleMainPilotPreset v) j))
      (v.center c s S) (c.length * cell S n))
    (hWorking : MainWorkingPlacement tripleMainHeadPacking T s S (tripleMainPilotPreset (n := n))) :
    triplePatternLibrary.grid T S n s L.grid ∧ Lab.marked T S n s L.grid :=
  ⟨L.libraryGrid triplePatternLibrary tripleMainPilotPreset hPlacement,
    L.marked_of_library tripleMainHeadPacking tripleMainPilotPreset hPlacement
      (fun i => triplePatternLibrary_pilotAt_headShape ⟨2, hPlacement (.relay i)⟩)
      (tripleMainPilotPreset_spacing (hPlacement .source 0).1) hWorking⟩

omit [Fintype ι] in
/-- An original pilot retains its installed realization in the enlarged library. -/
theorem triplePatternLibrary_pilotAt_of_dual {F : ι → Slice} {P : Pilot ι}
    {p : Space3} {d : ℝ} (h : dualPatternLibrary.pilotAt F P p d) :
    triplePatternLibrary.pilotAt F P p d := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i.castAdd 1, fun j => ?_⟩
  rw [triplePatternLibrary_pilotOld]
  exact hi j

/-- The enlarged library can be used in the same calibration grid without
altering any placed profile, tag, or support ball. -/
theorem triplePatternLibrary_trialCells_of_dual (z : QG.Canonical.Timing.Check) (side : Rails ι)
    (Q : QG.Canonical.Timing.TrialGrid T.modes)
    (h : QG.Canonical.Timing.trialCells T dualPatternLibrary z side Q S n) :
    QG.Canonical.Timing.trialCells T triplePatternLibrary z side Q S n := by
  refine ⟨h.1, triplePatternLibrary_pilotAt_of_dual h.2.1, fun direct hAlt => ?_⟩
  obtain ⟨hTag, hWork, hPilot, hDisjoint⟩ := h.2.2 direct hAlt
  exact ⟨hTag, hWork, triplePatternLibrary_pilotAt_of_dual hPilot, hDisjoint⟩

end QG.Scalar.Laboratory
