import QG.Scalar.Laboratory.Communication.Offers.PassageReadout

/-! Use one simultaneous grid and its actual switches and instrument
throughout the main passage and both readout clauses. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing MeasureTheory

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- Extract the exact canonical passage, bin, and stamp conclusions from
the simultaneous source, terminal, and relay readings of one grid. -/
theorem mainTiming_passage_readout (T : Installation w ι) (s : Program)
    {S t δ Δ : ℝ} {n : ℕ} (Q : PilotGrid T.modes (T.pilot s) n)
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2*S/(n : ℝ)^4 < δ * window S n)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hLast : Q.last = T.output s)
    (hSwitch : switchAt true (terminal s S n .second) (cell S n) Q.endSwitch)
    (hPrinted : printedTimes Q.endRead s S n (T.label s+1) (commands s S n) (T.triggers s))
    (hClock : T.clock s = T.modes.axes (Set.range (T.output s)))
    (hTiming : timing Q s S δ (T.label s) (T.switch s) t (T.install s) (T.openAt s t)) :
    Passage T s S n δ Δ t ∧
    (∀ a ∈ Set.Icc t (terminal s S n .second), Bins T s S n δ t a) ∧
    ∀ input ∈ allowed, ∃ ρ ν,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second-t)) input ρ ∧
      Prints (T.triggers s) 0 ρ ν ∧
      ν.real {r | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1-δ ∧
      ∀ U, MeasurableSet U → ((T.triggers s).event 0 U).pull 1 ∈ T.clock s := by
  rcases Q with ⟨last, relay, source, endRead, clock, endSwitch, y⟩
  change last = T.output s at hLast
  subst last
  let stop := terminal s S n .second
  have hWindow : 0 ≤ window S n := by unfold window cell link; positivity
  have hStopSwitch : endSwitch stop = 1 := (hSwitch.2 stop).2.1 rfl (by
    change |stop - stop| ≤ 0.01 * cell S n
    rw [sub_self, abs_zero]
    unfold cell link
    positivity)
  have hPre (a : ℝ) (ha : a ∈ Set.Icc (-S) t) : ∃ ρ,
      Reduced (waitMap x ((a+S)*c.length)) (T.install s) ρ ∧
      covers source ρ n (targetRow S (T.label s) (T.switch s) a) δ := by
    obtain ⟨ρ, hρ, hRead⟩ := hTiming.1 a ha
    exact ⟨ρ, hρ, hRead.1⟩
  have hPost (input : State (Register ScalarModel.Lab.Letter)) (hInput : input ∈ allowed)
      (a : ℝ) (ha : a ∈ Set.Icc t stop) : ∃ ρ,
      Reduced ((T.openAt s t).localOutput (a-t)) input ρ ∧
      covers source ρ n (targetRow S (T.label s) (T.switch s) a) δ := by
    obtain ⟨ρ, hρ, hRead⟩ := hTiming.2 input hInput a ⟨ha.1, by linarith [ha.2]⟩
    exact ⟨ρ, hρ, hRead.1⟩
  have hEnd (input : State (Register ScalarModel.Lab.Letter)) (hInput : input ∈ allowed) : ∃ ρ,
      Reduced ((T.openAt s t).localOutput (stop-t)) input ρ ∧
      covers endRead ρ n (targetRow S (T.label s+1) (fun _ => 1) stop) δ := by
    obtain ⟨_, hStop, _⟩ := mainPassage_meshes s hS hn hdiv ht hΔ hWidth hδ₁
    obtain ⟨ρ, hρ, hRead⟩ := hTiming.2 input hInput stop ⟨hStop, le_add_of_nonneg_right hWindow⟩
    refine ⟨ρ, hρ, ?_⟩
    simpa only [targetRow, hStopSwitch] using hRead.2.1
  exact ⟨mainPassage_of_covers T s source endRead hS hn hdiv ht hΔ hWidth hδ hδ₁ hPrinted
    hPre hPost hEnd, fun a ha => mainBins_of_covers T s source (by omega) hδ hδ₁
    (fun input hInput => hPost input hInput a ha),
    mainPrint_of_covers T s endRead hS hn hdiv hδ hδ₁
      (endClock_resolution_of_width hS (by omega) hWidth) hPrinted hClock hEnd⟩


end QG.Scalar.Measurements.Laboratory
