import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows
import QG.Scalar.Laboratory.Communication.Offers.CoverTransfer
import QG.Scalar.Laboratory.Communication.Offers.ShiftedPilot
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransport

/-! Physical joint pilot coverage from centered, dated ordinary columns. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {P : Pilot ι} {J : Unitary x.H x.H} {n : ℕ} {δ : ℝ}

/-- The original physical dial has the ordinary fourth-moment tail on the
working-gauge image of each dated column, summed with its squared mass. -/
theorem datedPilot_projected_columns_le (D : Ordinary A) (W : Dials A P)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (y : Means ι) (u : ℝ) (hn : 2 ≤ n) (target : Values)
    (hCenter : ∀ i : Fin 10, y (P i) u = gain n * target i) (v : ℕ → x.H.E)
    (hMass : (∑' k, ENNReal.ofReal (‖v k‖ ^ 2)) ≤ 1)
    (hv : ∀ k i, v k ∈ zeroOccupation D.toColumns (P i)) :
    (∑' k, ENNReal.ofReal (‖W.joint.P {z | passes n z target 1}ᶜ
      (J (x.F.D (datedPilotLabel A y u) (v k)))‖ ^ 2)) ≤ ENNReal.ofReal (90 / (n : ℝ) ^ 28) := by
  obtain ⟨M, hM, _⟩ := QG.Scalar.Laboratory.labOrdinaryPilotDials_exists a B b hx A P
  have hTransport := WorkingTransport.meter_transport hJ M W hM
  let F := {z | passes n z target 1}ᶜ
  let q := 90 / (n : ℝ) ^ 28
  have hF : MeasurableSet F := (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
  have hq : 0 ≤ q := by dsimp [q]; positivity
  calc
    _ ≤ ∑' k, ENNReal.ofReal (q * ‖v k‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply ENNReal.ofReal_le_ofReal
      rw [← hTransport F hF, LinearIsometryEquiv.norm_map]
      exact datedPilot_ordinary_tail D M hM y u hn target hCenter (hv k)
    _ = ENNReal.ofReal q * ∑' k, ENNReal.ofReal (‖v k‖ ^ 2) := by
      simp only [ENNReal.ofReal_mul hq, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal q * 1 := by gcongr
    _ = _ := mul_one _

/-- The centered comparison implies coverage on the original reached
pre-offer state and its actual dial. -/
theorem covers_of_datedPilot_before (D : Ordinary A) (W : Dials A P)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary B b) (y : Means ι) (u : ℝ) (hn : 2 ≤ n) (target : Values)
    (hCenter : ∀ i : Fin 10, y (P i) u = gain n * target i) (v : ℕ → x.H.E)
    (hMass : (∑' k, ENNReal.ofReal (‖v k‖ ^ 2)) ≤ 1)
    (hv : ∀ k i, v k ∈ zeroOccupation D.toColumns (P i))
    {ρ σ : State x.H} {j : ℕ} {s : ℝ}
    (hOut : Reduced (waitMap x ((s + physicalS j) * c.length)) ρ σ)
    (hError : centreColumnError (bareColumn ρ j s)
      (fun k => J (x.F.D (datedPilotLabel A y u) (v k))) ≤
        ENNReal.ofReal (clockProjectionBudget n 32 δ))
    (hTail : 90 / (n : ℝ) ^ 28 ≤ clockProjectionBudget n 32 δ) :
    covers W σ n target δ := by
  apply (covers_iff_failure_probability W σ n target δ).mpr
  have hIdeal := (datedPilot_projected_columns_le D W hJ a B b hx y u hn target hCenter v hMass hv).trans
    (ENNReal.ofReal_le_ofReal hTail)
  have hb := clockProjectionBudget_nonneg n 32 δ
  exact (before_projection_probability_le W.joint (QG.Scalar.Laboratory.measurableSet_passes n target 1).compl
    ρ σ j s (fun k => J (x.F.D (datedPilotLabel A y u) (v k))) hb hb hOut hIdeal hError).trans
      (clockProjectionBudget_before (d := 32) le_rfl le_rfl)

end QG.Scalar.Measurements.Laboratory
