import QG.Scalar.Laboratory.Communication.Offers.MainTiming
import QG.Scalar.Laboratory.Communication.Offers.TimingReadout

/-! Passage, bins and complete stamp readout for the installed main grid. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Measurements.Laboratory.DatedRun

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H}
  {s : Program} {t δ Δ : ℝ}

local notation "S" => physicalS j
local notation "T" => E.apparatus install

/-- The actual main timing supplies the canonical passage, clock bins
and terminal stamp effects of the installed apparatus. -/
theorem main_passage_readout (R : DatedRun E E.D install (.inl s) (install s) δ)
    (hDiv : 4 ∣ n) (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ)
    (hΔ : S * Δ < δ * window S n) (hWidth : 2 * S / (n : ℝ) ^ 4 < δ * window S n)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    Passage T s S n δ Δ t ∧
    (∀ a ∈ Icc t (terminal s S n .second), Bins T s S n δ t a) ∧
    ∀ input ∈ allowed, ∃ ρ ν,
      Reduced (((T).openAt s t).localOutput (terminal s S n .second - t)) input ρ ∧
      Prints ((T).triggers s) 0 ρ ν ∧
      ν.real {r | onTime s S n δ (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1 - δ ∧
      ∀ U, MeasurableSet U → (((T).triggers s).event 0 U).pull 1 ∈ (T).clock s := by
  have hGeometry := E.geometry install s
  have hLighting := hGeometry.2.2.2.2
  exact mainTiming_passage_readout T s (E.grid install s) E.hS E.hn hDiv ht hΔ hWidth hδ hδ'
    hGeometry.1 hLighting.2.2.2.1 (E.printed install s) rfl (R.main_timing hDiv ht hTail)

end QG.Scalar.Measurements.Laboratory.DatedRun
