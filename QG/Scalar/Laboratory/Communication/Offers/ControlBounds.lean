import QG.Scalar.Laboratory.Communication.Offers.StageLighting

/-! The printed stencils and both lighting tests are monotone in the control bound. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private StageLighting.printed_mono from QG.Scalar.Laboratory.Communication.Offers.StageLighting

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L : Pilot ι} {n : ℕ} {S C C' : ℝ}

/-- A larger nonnegative control bound preserves every printed row. -/
theorem stencil_control_mono {Q : PilotGrid A L n} {R : Wiring ι} {F : ι → Slice} {s : Program}
    (hC : 0 ≤ C) (hle : C ≤ C') (h : stencil Q R F s S C) : stencil Q R F s S C' := by
  obtain ⟨hSource, hTerminal, hRelay, hDisjoint⟩ := h
  exact ⟨StageLighting.printed_mono hC hle hSource, StageLighting.printed_mono hC hle hTerminal,
    fun i => StageLighting.printed_mono hC hle (hRelay i), hDisjoint⟩

/-- The main lighting control bounds the tag and total switch slew. -/
theorem lighting_control_mono {Q : PilotGrid A L n} {s : Program} {tag : ℤ} {u : ℝ → ℝ}
    (hle : C ≤ C') (h : lighting Q s S C tag u) : lighting Q s S C' tag u := by
  obtain ⟨hMod, hTag, hSource, hEnd, hSmooth, hRows⟩ := h
  refine ⟨hMod, hTag.trans hle, hSource, hEnd, hSmooth, fun t ht => ?_⟩
  obtain ⟨hOutside, hSlew, hValue⟩ := hRows t ht
  exact ⟨hOutside, hSlew.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)), hValue⟩

/-- The trial lighting control bounds the printed rows, tags and slew for each alternative. -/
theorem trialLighting_control_mono [Fintype ι] {T : Installation w ι} {z : Check}
    {P : TrialGrid T.modes} {y : Means ι}
    (hC : 0 ≤ C) (hle : C ≤ C') (h : trialLighting T z S n C P y) :
    trialLighting T z S n C' P y := by
  obtain ⟨hSmooth, hOutside, hPrinted, hEndTag, hEndSwitch, hEntrances⟩ := h
  refine ⟨hSmooth, hOutside, StageLighting.printed_mono hC hle hPrinted, hEndTag.trans hle, hEndSwitch, ?_⟩
  intro direct hAlt
  obtain ⟨hEntry, hDisjoint, hTag, hSwitch, hRows⟩ := hEntrances direct hAlt
  refine ⟨StageLighting.printed_mono hC hle hEntry, hDisjoint, hTag.trans hle, hSwitch, fun t ht => ?_⟩
  obtain ⟨hSlew, hValue⟩ := hRows t ht
  exact ⟨hSlew.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)), hValue⟩

end QG.Scalar.Measurements.Laboratory
