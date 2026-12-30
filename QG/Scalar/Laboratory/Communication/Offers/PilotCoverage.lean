import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.PilotGatePath
import QG.Scalar.Laboratory.Communication.Offers.PilotVacancy
import QG.Scalar.Laboratory.Communication.Controllers.Demodulation

/-! Pilot coverage and blank input columns before an offer on an installed preset. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel ScalarModel.Lab Canonical.Timing

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ} {ε δ a : ℝ}
  {E : Equipment w (physicalS j) n} {install : Program → State x.H} {p : Preset}
  {J : Unitary x.H x.H} {G : ℝ → Unitary x.H x.H} {ρ σ : State x.H}
  {C : Canonical.Timing.Circle E.D (physicalS j) ε (means E install p) (gates E install p) (slots E install p)}

local notation "S" => physicalS j
local notation "y" => means E install p

/-- The actual reached pre-offer state is covered on all ten selected pilots. -/
theorem covers_of_datedBefore {P : Pilot (StageIndex n)} (W : Dials E.modes P)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (hUse : uses C (StageParity.drive E.D S))
    (hG : GateDerivative C G) (hInit : ∀ v, G (-1) v = v)
    (hDated : DatedBefore E.D j y J G ρ a δ)
    (hOut : Reduced (waitMap x ((a + S) * c.length)) ρ σ)
    (target : Values) (hAddress : ∀ i : Fin 10, P i ∈ StageLayout.pilotModes n)
    (hCenter : ∀ i : Fin 10, y (P i) (a / S) = gain n * target i)
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  obtain ⟨τ, hVacant, hError⟩ := hDated
  have hn : 2 ≤ n := (by decide : 2 ≤ 4).trans E.hn
  refine covers_of_datedPilot_before E.D W hJ E.a E.B E.b E.hx y (a / S) hn target hCenter
    (fun k => G (a / S) (τ.vec k)) ?_ ?_ hOut hError hTail
  · simpa only [LinearIsometryEquiv.norm_map, state_square_sum] using
      (le_rfl : (1 : ℝ≥0∞) ≤ 1)
  · intro k i
    apply gate_path_preserves_pilots E install p C hUse hG hInit (P i) (hAddress i) (a / S)
    obtain ⟨v, hv⟩ := hVacant k
    rw [← hv]
    exact column_mem_zeroOccupation E.D.toColumns (a := 0) rfl v

/-- At a date when the gate fixes the all-zero column, the comparison
columns before the gauge are vacant at every nonpilot address. -/
theorem blank_columns_of_datedBefore (hDated : DatedBefore E.D j y J G ρ a δ)
    (hFix : ∀ v ∈ range (E.D.V 0), G (a / S) v = v) :
    ∃ v : ℕ → x.H.E,
      (∀ k i, i ∉ StageLayout.pilotModes n → v k ∈ zeroOccupation E.D.toColumns i) ∧
      centreColumnError (bareColumn ρ j a) (fun k => J (v k)) ≤
        ENNReal.ofReal (clockProjectionBudget n 32 δ) := by
  obtain ⟨τ, hVacant, hError⟩ := hDated
  have hFixed (k : ℕ) : G (a / S) (τ.vec k) = τ.vec k := hFix _ (hVacant k)
  refine ⟨fun k => x.F.D (datedPilotLabel E.modes y (a / S)) (τ.vec k), ?_, ?_⟩
  · intro k i hi
    exact datedPilot_mem_zeroOccupation_off E.D y (a / S)
      (fun l hl => congrFun (means_eq_zero_off_pilots E install p hl) (a / S)) (hVacant k) i hi
  · simpa only [hFixed] using hError

end QG.Scalar.Measurements.Laboratory.PresetTable
