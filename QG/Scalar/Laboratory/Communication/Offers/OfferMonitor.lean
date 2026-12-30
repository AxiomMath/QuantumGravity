import QG.Scalar.Laboratory.Communication.WorkingSpace.FlightMonitor
import QG.Scalar.Laboratory.Communication.Offers.FailureHistory
import QG.Scalar.Laboratory.Communication.Offers.ProgrammeOperated

/-! Aperture histories on the actual guarded main and supplementary offers. -/

noncomputable section

open Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Canonical.Timing
open private comparedOnOrdinary_row comparedTrialOnOrdinary_row
  from QG.Scalar.Laboratory.Communication.Offers.ProgrammeFollows

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n q d : ℕ}
  {δ ε t : ℝ} {H : Hilbert} {τ : State x.H}

private theorem monitor_register_budget {β : Type} [Fintype β] (hβ : Fintype.card β ≤ 32) (ε : ℝ) :
    2 * (Fintype.card β : ℝ) * (ε ^ 2 / 64) ≤ ε ^ 2 := by
  have hCard : (Fintype.card β : ℝ) ≤ 32 := by exact_mod_cast hβ
  calc
    _ ≤ 2 * 32 * (ε ^ 2 / 64) := by gcongr
    _ = _ := by ring

private theorem monitor_letter_card : Fintype.card ScalarModel.Lab.Letter ≤ 32 := by
  norm_num [ScalarModel.Lab.Letter, Fintype.card_prod, Fintype.card_fin]

private theorem monitor_flag_card : Fintype.card ScalarModel.Lab.Flag ≤ 32 := by
  norm_num [ScalarModel.Lab.Flag, ScalarModel.Lab.Letter, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]

variable (E : Equipment w (physicalS j) n) (U : Canonical.Timing.StockBand E.modes j δ)
  (hD : U.D = E.D) (Z : Aperture w j d) (V : x.H.E →L[ℂ] H.E)
  (hV : ∀ u, ev u (apertureFailure Z) = ((‖V u‖ ^ 2 : ℝ) : ℂ))

include hD hV

/-- The original main stock and the two actual opening flags cover
their full guarded intervals. -/
theorem main_checkedHistory_of_flightMonitor (install : Program → State x.H) (s : Program)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hCost : ProgrammeCosts U q E.ordinaryRows (install s) τ)
    (hMonitor : FlightMonitor U q E.ordinaryRows τ V (ε ^ 2 / 64)) :
    checkedHistory Z s n t ε (install s) (E.opening install s t) := by
  obtain ⟨hDate, hStop⟩ := main_offer_dates s E.hS E.hn ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  let M := comparedOnOrdinary hD.symm (E.compared install s t)
  have hRows (l : ScalarModel.Lab.Letter) (f : ScalarModel.Lab.Flag) : M.row l f ∈ E.ordinaryRows := by
    dsimp only [M]
    rw [comparedOnOrdinary_row]
    exact E.main_mem install hSlab s l f
  have hOperated := hCost.main M hDate hStop hRows
  refine ⟨?_, ?_⟩
  · intro a ha
    exact before_aperture_confidence Z V hV (install s) a
      (hMonitor.before_columns (hCost.before t hSlab.2) hSlab.2 ha)
      (div_le_self (sq_nonneg _) (by norm_num))
  · intro input _ a ha
    refine opening_aperture_confidence Z V hV (E.opening install s t) (E.stock_reduced install s t)
      ?_ (monitor_register_budget monitor_letter_card ε) input
    intro l accept
    let f : ScalarModel.Lab.Flag := if accept then none else some l
    exact hMonitor.post_columns (hRows l f) hSlab hStop ha _ (hOperated l f a ha).1

/-- The exact waited stock and both physical flags of a trial offer
give an enclosure on its full guarded read window. -/
theorem trialOffer_enclosed_of_flightMonitor {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (hCard : Fintype.card β ≤ 32) (z : Check) (direct : Bool) (hLocal : z.local)
    (ρ : State x.H) (o : TrialOffer E z direct ρ t press) (inputs : Set (State (Register β)))
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (hRows : t ∈ Icc (-physicalS j) (4 * physicalS j) → ∀ l f, o.compared.row l f ∈ E.ordinaryRows)
    (hCost : ProgrammeCosts U q E.ordinaryRows ρ τ)
    (hMonitor : FlightMonitor U q E.ordinaryRows τ V (ε ^ 2 / 64)) :
    trialEnclosed Z (trialShot o.fresh inputs ρ t
      (z.whenRead (physicalS j) n .second + window (physicalS j) n)) ε := by
  obtain ⟨hDate, hStop⟩ := trial_offer_dates z direct E.hS E.hn hLocal ht
  have hSlab : t ∈ Icc (-physicalS j) (4 * physicalS j) := ⟨hDate.1, hDate.2.trans hStop⟩
  let M := comparedTrialOnOrdinary hD.symm o.compared
  have hOrdinary (l : β) (f : Option β) : M.row l f ∈ E.ordinaryRows := by
    dsimp only [M]
    rw [comparedTrialOnOrdinary_row]
    exact hRows hSlab l f
  have hOperated := hCost.trial M hDate hStop hOrdinary
  refine ⟨?_, ?_⟩
  · intro a ha
    exact before_aperture_confidence Z V hV ρ a
      (hMonitor.before_columns (hCost.before t hSlab.2) hSlab.2 ha)
      (div_le_self (sq_nonneg _) (by norm_num))
  · intro input _ a ha
    refine trial_aperture_confidence Z V hV o.fresh o.stock_reduced
      ?_ (monitor_register_budget hCard ε) input
    intro l accept
    let f : Option β := if accept then none else some l
    exact hMonitor.post_columns (hOrdinary l f) hSlab hStop ha _ (hOperated l f a ha).1

variable (install : Program → State x.H) (z : Check) (ρ : State x.H) (hLocal : z.local)
  (hCost : ProgrammeCosts U q E.ordinaryRows ρ τ)
  (hMonitor : FlightMonitor U q E.ordinaryRows τ V (ε ^ 2 / 64))

include hLocal hCost hMonitor

theorem standbyOffer_enclosed_of_flightMonitor (direct : Bool)
    (inputs : Set (State (Register ScalarModel.Lab.Letter)))
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    trialEnclosed Z (trialShot (E.standbyOffer install z direct ρ t).fresh inputs ρ t
      (z.whenRead (physicalS j) n .second + window (physicalS j) n)) ε :=
  E.trialOffer_enclosed_of_flightMonitor U hD Z V hV monitor_letter_card z direct hLocal ρ
    (E.standbyOffer install z direct ρ t) inputs ht (fun h => E.standby_mem install h z direct ρ)
    hCost hMonitor

theorem pairedOffer_enclosed_of_flightMonitor (direct : Bool)
    (inputs : Set (State (Register ScalarModel.Lab.Letter)))
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    trialEnclosed Z (trialShot (E.pairedOffer install z direct ρ t).fresh inputs ρ t
      (z.whenRead (physicalS j) n .second + window (physicalS j) n)) ε :=
  E.trialOffer_enclosed_of_flightMonitor U hD Z V hV monitor_letter_card z direct hLocal ρ
    (E.pairedOffer install z direct ρ t) inputs ht (fun h => E.paired_mem install h z direct ρ)
    hCost hMonitor

theorem memoryOffer_enclosed_of_flightMonitor (last : Bool)
    (inputs : Set (State (Register ScalarModel.Lab.Letter)))
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    trialEnclosed Z (trialShot (E.memoryOffer install z last ρ t).fresh inputs ρ t
      (z.whenRead (physicalS j) n .second + window (physicalS j) n)) ε :=
  E.trialOffer_enclosed_of_flightMonitor U hD Z V hV monitor_letter_card z true hLocal ρ
    (E.memoryOffer install z last ρ t) inputs ht (fun h => E.memory_mem install h z last ρ)
    hCost hMonitor

theorem recordOffer_enclosed_of_flightMonitor (last : Bool)
    (inputs : Set (State (Register ScalarModel.Lab.Flag)))
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    trialEnclosed Z (trialShot (E.recordOffer install z last ρ t).fresh inputs ρ t
      (z.whenRead (physicalS j) n .second + window (physicalS j) n)) ε :=
  E.trialOffer_enclosed_of_flightMonitor U hD Z V hV monitor_flag_card z true hLocal ρ
    (E.recordOffer install z last ρ t) inputs ht (fun h => E.record_mem install h z last ρ)
    hCost hMonitor

end QG.Scalar.Measurements.Laboratory.Equipment
