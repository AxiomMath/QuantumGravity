import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingAxes
import QG.Scalar.Laboratory.Communication.WorkingSpace.ScaleMeterDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.LowOpening
import QG.Scalar.Laboratory.Communication.WorkingSpace.LowRows
import QG.Scalar.Laboratory.Communication.Offers.MatchedProgramme
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowTests

/-! Every ordinary programme row and its adjoint admit a commuting,
contractive comparison on the corrected working frame. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Recognition Boson Canonical.Timing Canonical.InstalledSupply
open private lowRows_pullOp_adjoint from QG.Scalar.Laboratory.Communication.WorkingSpace.LowRows

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w₀ : Field x} {n m : ℕ}

/-- Uniformly over the equipment and over its programme, the installed
corrected axes supply both row tests on the common original graph. -/
theorem eventually_programmeDifferences (E₀ : Equipment w₀ 1 n)
    (F₀ : Canonical.Spares.Frame E₀.D m) (w : Field x) :
    ∃ δ : ℕ → ℝ, RapidError δ ∧ ∀ᶠ j : ℕ in atTop,
      ∀ (E : Equipment w (physicalS j) n), E.D = ScaledSpares.stageOrdinary E₀ E →
        ∀ {ε : ℝ} (U : Canonical.Timing.StockBand E.modes j ε) {F : Canonical.Spares.Frame U.D m} {order : ℕ}
          (P : Frame U F order),
          P.q = dilate (physicalS j) ∘ referenceQ x (physicalS j) F₀.q →
          P.p = dilate (physicalS j) ∘ referenceP x (physicalS j) F₀.q F₀.p →
          ∀ G : Unitary x.H x.H, QG.Scalar.Laboratory.LabWorkingGauge E.modes G →
            ∀ Q ∈ E.ordinaryRows,
              RowTests x E₀.B j (meterDepth (StageIndex n)) (δ j) (carry G Q) Q := by
  obtain ⟨δ, hRapid, hMeter⟩ := eventually_meterDifferences E₀.a E₀.B E₀.b E₀.hx w
    (StageIndex n) n E₀.positive
  have hAxis := E₀.eventually_referenceWorkingAxes F₀ (2 * meterDepth (StageIndex n) + 3)
  refine ⟨δ, hRapid, ?_⟩
  filter_upwards [hAxis, hMeter] with j hAxes hRows
  obtain ⟨hRefQ, hRefP, hRawQ, hRawP, hErrQ, hErrP⟩ := hAxes
  obtain ⟨_, hCompare⟩ := hRows
  intro E hD ε U F order P hPq hPp G hG Q hQ
  let qRef := fun i : StageIndex n => referenceQ x (physicalS j) F₀.q (.inl i)
  let pRef := fun i : StageIndex n => referenceP x (physicalS j) F₀.q F₀.p (.inl i)
  obtain ⟨A', hAq, hAp, hLowQ, hLowP, hDials⟩ :=
    installed_working_frame_exists E₀.a E₀.B E₀.b E₀.hx P
  have hL : PhysicalLadders w j qRef pRef A'.toColumns := by
    apply physicalLadders_of_dilatedAxes A'
    · simp only [hAq, hPq, qRef, Function.comp_def]
    · simp only [hAp, hPp, pRef, Function.comp_def]
  obtain ⟨hScaleQ, hScaleP⟩ := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hR := physicalLadders_of_dilatedAxes E.modes hScaleQ hScaleP
  obtain ⟨M⟩ := Equipment.exists_matchedProgramme E₀ E A' hG hDials hD hQ
  have hAxesPhysical (i : Fin 10) (V : Set ℝ) (hV : MeasurableSet V) :
      M.physical.meter.P {y | y i ∈ V} = (w.Φ (dilate (physicalS j) (E₀.modes.q (M.pilot i)))).P V := by
    rw [M.physical_joint]
    simpa only [hScaleQ, Function.comp_apply] using M.physicalDials.read i V hV
  have hAxesIntermediate (i : Fin 10) (V : Set ℝ) (hV : MeasurableSet V) :
      M.intermediate.meter.P {y | y i ∈ V} = (w.Φ (dilate (physicalS j) (qRef (M.pilot i)))).P V := by
    rw [M.intermediate_joint]
    simpa only [hAq, hPq, Function.comp_apply, qRef] using M.intermediateDials.read i V hV
  have hAxesOrdinary (i : Fin 10) (V : Set ℝ) (hV : MeasurableSet V) :
      M.ordinary.meter.P {y | y i ∈ V} = (w.freeΦ (E₀.modes.q (M.pilot i))).P V :=
    (M.ordinary_axes i V hV).trans (E₀.freeEvents_eq w (E₀.modes.skew.1 (M.pilot i)).1 hV)
  have hPhysical := (hCompare hRawQ hRawP hRefQ hRefP (hErrQ.symm hRefQ hRawQ)
    (hErrP.symm hRefP hRawP) E.modes.toColumns A'.toColumns hR
    M.pilot M.physical M.intermediate (M.physical_tag.trans M.intermediate_tag.symm)
    M.weight M.physical_write M.intermediate_write hAxesPhysical M.physical_match).1 hL hAxesIntermediate
  have hOrdinary := (hCompare hRefQ hRefP hRawQ hRawP hErrQ hErrP A'.toColumns E₀.D.toColumns hL
    M.pilot M.intermediate M.ordinary M.intermediate_tag M.weight M.intermediate_write M.ordinary_write
    hAxesIntermediate M.ordinary_match).2 (E₀.freeLadders_of_field w) hAxesOrdinary
  have hMem := M.physical_match.mem_rows.2
  have hNorm := M.intermediate.norm_rows n (physicalS j) _ hMem
  have hMeterEq : M.intermediate =
      MeterWriter.mk M.intermediateDials.joint M.intermediate.tag M.intermediate.write :=
    congrArg (fun J => MeterWriter.mk J M.intermediate.tag M.intermediate.write) M.intermediate_joint
  have hMem' : M.intermediateRow ∈
      (MeterWriter.mk M.intermediateDials.joint M.intermediate.tag M.intermediate.write).rows n
        (physicalS j) := by rw [← hMeterEq]; exact hMem
  have hWriter : WriterGraph.Supported A'.toColumns M.intermediate.write.toContinuousLinearMap :=
    ⟨M.occupations, M.weight, M.intermediate_write⟩
  have hCommute := MeterWriter.rows_bandCommutes E₀.a E₀.B E₀.b E₀.hx A' hLowQ hLowP
    M.intermediateDials M.intermediate.write hWriter M.intermediate.tag n (physicalS j) hMem'
  refine ⟨⟨M.intermediateRow, hCommute.1, hNorm, hPhysical.1, hOrdinary.1⟩,
    ⟨M.intermediateRow.adjoint, hCommute.2, ?_, hPhysical.2, ?_⟩⟩
  · simpa only [← ContinuousLinearMap.star_eq_adjoint, norm_star] using hNorm
  · rw [lowRows_pullOp_adjoint]
    exact hOrdinary.2

end QG.Scalar.Measurements.Laboratory
