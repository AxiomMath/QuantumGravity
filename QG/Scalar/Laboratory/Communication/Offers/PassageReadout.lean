import QG.Scalar.Laboratory.Communication.Offers.PassageConfidence
import QG.Scalar.Laboratory.Controls.LabPilotAlgebra

/-! Read the canonical bins and the complete stamp law from the same
untested states and the same actual terminal instrument. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness MeasureTheory

open private terminalClock_offset from QG.Scalar.Measurements.Survey.Apparatus.PilotTrigger
open private end_cover_budget from QG.Scalar.Laboratory.Communication.Offers.PassageConfidence

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- The actual post-load entrance dial gives the two adjacent clock bins. -/
theorem mainBins_of_covers (T : Installation w ι) (s : Program)
    (D : Dials T.modes (T.pilot s)) {S t a δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hCover : ∀ input ∈ allowed, ∃ ρ,
      Reduced ((T.openAt s t).localOutput (a-t)) input ρ ∧
      covers D ρ n (targetRow S (T.label s) (T.switch s) a) δ) :
    Bins T s S n δ t a := by
  intro input hInput
  obtain ⟨ρ, hρ, hRead⟩ := hCover input hInput
  refine ⟨ρ, hρ, ?_⟩
  have h := QG.Scalar.Laboratory.labDials_bins_probability D ρ hn S a δ (T.label s) (T.switch s) hRead
  have hDen : 1 ≤ ((n : ℝ)+1)^8 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hBudget : (δ / ((n : ℝ)+1)^8)^2 ≤ δ :=
    (pow_le_pow_left₀ (by positivity) (div_le_self hδ hDen) 2).trans (by nlinarith)
  exact (show 1 - δ ≤ 1 - (δ / ((n : ℝ)+1)^8)^2 by linarith).trans h

/-- The print law of the installed trigger meets the counted chronology
and has every measurable effect in the same output pilot algebra. -/
theorem mainPrint_of_covers (T : Installation w ι) (s : Program)
    (D : Dials T.modes (T.output s)) {S t δ : ℝ} {n : ℕ}
    (hS : 0 < S) (hn : 4 ≤ n) (hdiv : 4 ∣ n) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hRes : S * resolution n 7 ≤ δ * window S n)
    (hPrinted : printedTimes D s S n (T.label s+1) (commands s S n) (T.triggers s))
    (hClock : T.clock s = T.modes.axes (Set.range (T.output s)))
    (hCover : ∀ input ∈ allowed, ∃ ρ,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second-t)) input ρ ∧
      covers D ρ n (targetRow S (T.label s+1) (fun _ => 1) (terminal s S n .second)) δ) :
    ∀ input ∈ allowed, ∃ ρ ν,
      Reduced ((T.openAt s t).localOutput (terminal s S n .second-t)) input ρ ∧
      Prints (T.triggers s) 0 ρ ν ∧
      ν.real {r | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1-δ ∧
      ∀ U, MeasurableSet U → ((T.triggers s).event 0 U).pull 1 ∈ T.clock s := by
  intro input hInput
  obtain ⟨ρ, hρ, hRead⟩ := hCover input hInput
  let read := stamp s S n (T.label s+1) (commands s S n)
  let μ := stateLaw ρ D.joint
  let ν := μ.map read
  let ok := {r : Stamp | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)}
  let pass := {y : Values | passes n y
    (targetRow S (T.label s+1) (fun _ => 1) (terminal s S n .second)) 1}
  have hMeas : Measurable read := hPrinted.1
  have hOk : MeasurableSet ok := QG.Scalar.Laboratory.measurableSet_onTime_stamp s S δ n
  have hPass : MeasurableSet pass := QG.Scalar.Laboratory.measurableSet_passes n _ 1
  have hMap (U : Set Stamp) (hU : MeasurableSet U) : ν.real U = μ.real (read ⁻¹' U) := by
    rw [measureReal_def, Measure.map_apply hMeas hU, measureReal_def]
  refine ⟨ρ, ν, hρ, ⟨⟨?_⟩, ?_⟩, ?_, ?_⟩
  · rw [show ν = μ.map read by rfl, Measure.map_apply hMeas .univ, Set.preimage_univ, measure_univ]
  · intro U hU
    rw [hMap U hU]
    change μ.real (read ⁻¹' U) = (ρ.read (((T.triggers s).event 0 U).pull 1)).re
    rw [hPrinted.2 U hU, readProjection _ _ (hU.preimage hMeas), Complex.ofReal_re]
  · have hSub : pass ⊆ read ⁻¹' ok := fun _ hy =>
      QG.Scalar.Laboratory.onTime_stamp s hS hn hdiv hδ₁ hy (terminalClock_offset hS hRes hy)
    have hProb := end_cover_budget D ρ hn hδ hδ₁ _ hRead
    change 1 - δ/2 ≤ probability ρ (D.joint.P pass) at hProb
    rw [probability, readProjection _ _ hPass, Complex.ofReal_re] at hProb
    change 1 - δ/2 ≤ μ.real pass at hProb
    rw [hMap ok hOk]
    exact (show 1 - δ ≤ 1 - δ/2 by linarith).trans (hProb.trans (measureReal_mono hSub))
  · intro U hU
    have hPreimage := hU.preimage hMeas
    rw [hClock, hPrinted.2 U hU, ← boundedInd _ hPreimage]
    exact QG.Scalar.Laboratory.labDials_bounded_mem_pilotAxes D (indBB hPreimage)

end QG.Scalar.Measurements.Laboratory
