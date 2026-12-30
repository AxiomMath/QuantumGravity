import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeriesAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableTranslated

/-! Smooth dependence of the windowed symbol and every translated Cartesian jet. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Measurements.Stations
open private frame_translated_section_iterated from QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableTranslated

set_option autoImplicit false

local notation "Phase" => Space3 × Space3

theorem flight_frame_time_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) {F : E → Space3 → Space3 → ℂ} {a : Space3 → ℂ}
    (h : FlightFrameSeparable I F a) :
    ContDiffOn ℝ ∞ (fun p : E × Phase => flightFrameWindowAt (F p.1) p.2 0) (I ×ˢ univ) ∧
    ∀ n, ∀ v : Fin n → PilotGrazingCoordinate, ContDiffOn ℝ ∞ (fun p : E × Phase =>
      pilotGrazingJet (flightFrameWindowAt (F p.1) p.2) n v) (I ×ˢ univ) := by
  obtain ⟨hWindow, hCompact, hZero, _⟩ := flight_frame_window
  let Q (p : E × Phase) := flightFrameWindow p.2.2 * F p.1 p.2.1 p.2.2
  have hQ : ContDiffOn ℝ ∞ Q (I ×ˢ univ) :=
    (h.localize hI isCompact_empty (empty_subset I) hWindow hCompact hZero).1
  refine ⟨?_, ?_⟩
  · simpa only [Q, flightFrameWindowAt, Prod.fst_zero, Prod.snd_zero, add_zero] using hQ
  · intro n v
    have hOpen : IsOpen (I ×ˢ (univ : Set Phase)) := hI.prod isOpen_univ
    have hDeriv : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ n Q) (I ×ˢ univ) := by
      intro p hp
      have hAt := (hQ p hp).contDiffAt (hOpen.mem_nhds hp)
      exact (hAt.iteratedFDeriv_right (m := ∞) (by simp)).contDiffWithinAt
    let restrict := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
      (fun _ : Fin n => ContinuousLinearMap.inr ℝ E Phase)
    let evaluate := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℂ
      (fun j => pilotGrazingBasis (v j))
    have hEvaluate : ContDiffOn ℝ ∞
        (fun p => evaluate (restrict (iteratedFDeriv ℝ n Q p))) (I ×ˢ univ) :=
      (evaluate.comp restrict).contDiff.comp_contDiffOn hDeriv
    refine (hEvaluate.const_smul (n.factorial : ℝ)⁻¹).congr ?_
    intro p hp
    change (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (fun w : Phase => Q (p.1, p.2 + w)) 0
      (fun j => pilotGrazingBasis (v j)) = _
    rw [frame_translated_section_iterated hI hQ hp.1 n]
    rfl

end QG.Scalar.Fields
