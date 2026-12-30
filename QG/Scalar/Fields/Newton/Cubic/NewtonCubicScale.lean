import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractGraph
import QG.Cutoffs.Differentiate

/-! Scale transport of the free graph and the ordinary Stone graph
for the cubic shell limit. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {H : Hilbert}

/-- The scaled displacement label supplies the laboratory graph weight,
and the scaled core and its displaced image both lie in the ideal
cubic shell domain. -/
theorem newton_cubic_scale (S : Sectors H) (c : Constants) {L : ℝ} (hL : 1 ≤ L)
    {f : Amp} (hf : Amplitude f) (hfW : ∀ k, Amplitude (weightAmp (labelWeight k) f)) :
    let X := dilate L (L • f)
    Amplitude X ∧ Amplitude (weightAmp (softConcentrationWeight c 255) X) ∧
      ∀ v : movingEnergyCore (S.fock c.hbar).energy,
        S.scaling L v.val ∈ (idealColourEnergyPower S c).domain ∧
        S.scaling L (S.displacement (L • f) v.val) ∈ (idealColourEnergyPower S c).domain := by
  intro X
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hScaledLabel : Amplitude (L • f) := line_valid hf L
  have hX : Amplitude X := dilate_valid hL₀ hScaledLabel
  have hLabelWeight : Amplitude (weightAmp (labelWeight 256) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW 256) L
  have hX256 : Amplitude (weightAmp (labelWeight 256) X) :=
    (response_dilated_label_weight_bound hL hScaledLabel 256 hLabelWeight).1
  have hMeasurable : Measurable (softConcentrationWeight c 255) := by
    unfold softConcentrationWeight
    fun_prop
  have hX255 : Amplitude (weightAmp (softConcentrationWeight c 255) X) := by
    refine (weightAmp_budget hX hMeasurable hX256 (Real.sqrt_nonneg c.hbar) (fun k => ?_)).1
    rw [abs_of_nonneg (labelWeight_nonneg _ _), softConcentrationWeight, abs_of_nonneg
      (mul_nonneg (pow_nonneg (by positivity) _) (Real.sqrt_nonneg _)),
      Real.sqrt_mul c.quantum.le, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hRoot : Real.sqrt ‖k‖ ≤ 1 + ‖k‖ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k, sq_nonneg ‖k‖]⟩
    calc
      _ ≤ (1+‖k‖)^255 * (1+‖k‖) := mul_le_mul_of_nonneg_left hRoot (by positivity)
      _ = (1+‖k‖)^256 := (pow_succ _ 255).symm
      _ ≤ labelWeight 256 k := by
        unfold labelWeight
        exact le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨_, _, hDisp⟩ := idealColourDisplacement_graph S c hX hX255 1
  refine ⟨hX, hX255, fun v => ?_⟩
  obtain ⟨_, hv, _⟩ := sharpReturn_scaling_power c S hL₀ (by norm_num : (0 : ℝ) ≤ 253)
    (movingCorePower_graph (S.fock c.hbar).energy 253 v)
  refine ⟨hv.1, ?_⟩
  obtain ⟨hDomain, _⟩ := hDisp ⟨S.scaling L v.val, hv.1⟩
  rw [S.scaling_displacement hL₀ hScaledLabel]
  simpa only [one_smul] using hDomain

/-- The dilation carries the ordinary Stone graph of the inverse-scaled
label to the ordinary Stone graph of the original label. -/
theorem newton_cubic_stone_scale (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {g : Amp} (hg : Amplitude g) {F G : Spectrum H}
    (hF : Stone F (fun t => S.displacement (t • g)))
    (hG : Stone G (fun t => S.displacement (t • dilate L⁻¹ g)))
    {v z : H.E} (hGraph : Graph G.operator v z) :
    Graph F.operator (S.scaling L v) (S.scaling L z) := by
  have hOld := (hG.2 v z).mpr hGraph
  have hNew := Cutoffs.fixedDerivative (unitaryOp (S.scaling L)) hOld
  change HasDerivAt (fun t : ℝ => S.scaling L (S.displacement (t • dilate L⁻¹ g) v))
    (S.scaling L (Complex.I • z)) 0 at hNew
  rw [map_smul] at hNew
  apply (hF.2 _ _).mp
  refine hNew.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change S.displacement (t • g) (S.scaling L v) =
    S.scaling L (S.displacement (t • dilate L⁻¹ g) v)
  have hLabel : dilate L (t • dilate L⁻¹ g) = t • dilate L (dilate L⁻¹ g) :=
    dilate_smul_amp L (t : ℂ) (dilate L⁻¹ g)
  rw [S.scaling_displacement hL (line_valid (dilate_valid (inv_pos.mpr hL) hg) t),
    hLabel, dilate_inverse hL]

end QG.Scalar.Fields
