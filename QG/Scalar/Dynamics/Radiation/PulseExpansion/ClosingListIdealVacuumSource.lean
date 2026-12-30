import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtract
import QG.Scalar.Fields.Returns.Laws.ChargeGraph

/-! Real linearity in the centre and the vacuum coefficient of the translated quadratic. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open private idealColourPower_one_add idealColourPower_smul
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourPolar_add_right
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private idealColourPolar_smul_right
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourExtractPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

private theorem idealVacuumSource_symbol_add (S : Sectors H) (A : Op H)
    {X Y a b : Amp} (hX : Amplitude X) (hY : Amplitude Y) (ha : Amplitude a) (hb : Amplitude b) :
    idealColourQuadraticSymbol S A (X + Y) a b =
      idealColourQuadraticSymbol S A X a b + idealColourQuadraticSymbol S A Y a b := by
  simp only [idealColourQuadraticSymbol, idealColourPower_one_add S hX hY,
    idealColourPolar_add_right S hX hY ha, idealColourPolar_add_right S hX hY hb,
    map_add, inner_add_left, inner_add_right]
  abel

private theorem idealVacuumSource_symbol_smul (S : Sectors H) (A : Op H)
    (t : ℝ) {X a b : Amp} (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) :
    idealColourQuadraticSymbol S A (t • X) a b = (t : ℂ) * idealColourQuadraticSymbol S A X a b := by
  change idealColourQuadraticSymbol S A ((t : ℂ) • X) a b = _
  simp only [idealColourQuadraticSymbol, idealColourPower_smul S _ _ hX, pow_one,
    idealColourPolar_smul_right S _ ha hX, idealColourPolar_smul_right S _ hb hX,
    map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

section CentreLinearity

variable (S : Sectors H) (c : Constants)
variable (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {A : Op H}
variable (hU : IdealColourGraphBound S c U) (hA : IdealColourCoherentSymbol S U A)
include hU hA

theorem idealColourQuadratic_centre_add {X Y : Amp}
    (hX : Amplitude X) (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (hY : Amplitude Y) (hYW : Amplitude (weightAmp (softConcentrationWeight c 255) Y))
    (hXYW : Amplitude (weightAmp (softConcentrationWeight c 255) (X+Y))) :
    idealColourQuadratic S c U (amplitude_add hX hY) hXYW =
      idealColourQuadratic S c U hX hXW + idealColourQuadratic S c U hY hYW := by
  have hSumBound : IdealColourGraphBound S c
      (idealColourQuadratic S c U hX hXW + idealColourQuadratic S c U hY hYW) := by
    obtain ⟨C, hC, hCX⟩ := idealColourQuadratic_graphBound S c U hX hXW hU
    obtain ⟨D, hD, hDY⟩ := idealColourQuadratic_graphBound S c U hY hYW hU
    refine ⟨C+D, add_nonneg hC hD, fun v => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hCX v) (hDY v))
  apply idealColour_graph_eq_of_symbol S c
    (idealColourQuadratic_graphBound S c U _ hXYW hU) hSumBound
  intro a ha z _ hd
  have hb := amplitude_valid c.quantum z
  simp only [LinearMap.add_apply, inner_add_right, add_div,
    idealColourQuadratic_symbol S c U _ _ hA ha hb hd]
  exact idealVacuumSource_symbol_add S A hX hY ha hb

theorem idealColourQuadratic_centre_smul {X : Amp} (t : ℝ)
    (hX : Amplitude X) (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (htW : Amplitude (weightAmp (softConcentrationWeight c 255) (t • X))) :
    idealColourQuadratic S c U (line_valid hX t) htW =
      (t : ℂ) • idealColourQuadratic S c U hX hXW := by
  apply idealColour_graph_eq_of_symbol S c
    (idealColourQuadratic_graphBound S c U _ htW hU)
    ((idealColourQuadratic_graphBound S c U hX hXW hU).smul _)
  intro a ha z _ hd
  have hb := amplitude_valid c.quantum z
  simp only [LinearMap.smul_apply, inner_smul_right, mul_div_assoc,
    idealColourQuadratic_symbol S c U _ _ hA ha hb hd]
  exact idealVacuumSource_symbol_smul S A t hX ha hb

/-- Subtracting a real multiple of the centre subtracts the same quadratic
column on every vector in the original graph. -/
theorem idealColourQuadratic_centre_sub_smul {X Y : Amp} (t : ℝ)
    (hX : Amplitude X) (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (hY : Amplitude Y) (hYW : Amplitude (weightAmp (softConcentrationWeight c 255) Y))
    (hDiff : Amplitude (X - t • Y))
    (hDiffW : Amplitude (weightAmp (softConcentrationWeight c 255) (X - t • Y)))
    (v : (idealColourEnergyPower S c).domain) :
    idealColourQuadratic S c U hDiff hDiffW v =
      idealColourQuadratic S c U hX hXW v - t • idealColourQuadratic S c U hY hYW v := by
  have he : X - t • Y = X + (-t) • Y := by rw [neg_smul, sub_eq_add_neg]
  have hNegW : Amplitude (weightAmp (softConcentrationWeight c 255) ((-t) • Y)) := by
    rw [weightAmp_real_smul]
    exact line_valid hYW _
  revert hDiff hDiffW
  rw [he]
  intro hDiff hDiffW
  rw [idealColourQuadratic_centre_add S c U hU hA hX hXW (line_valid hY (-t)) hNegW hDiffW,
    idealColourQuadratic_centre_smul S c U hU hA (-t) hY hYW hNegW]
  rw [LinearMap.add_apply, LinearMap.smul_apply, Complex.coe_smul, neg_smul, sub_eq_add_neg]

end CentreLinearity

private theorem idealVacuumSource_vacuum_power (S : Sectors H) (h p : ℝ) :
    Graph ((S.fock h).energy.power p) S.vac S.vac := by
  rw [show S.vac = (S.fock h).o from rfl, charge_power]
  refine (graphCongr _ ((powerMeas p).comp measurable_fst) bbOne.1 ?_).mpr (graphOne _ _)
  filter_upwards [vacuum_charge_ae (S.fock h)] with k hk
  simp [hk, powerSymbol]

/-- The vacuum as a vector in the laboratory graph. -/
def idealVacuumSource_vacuum (S : Sectors H) (c : Constants) :
    (idealColourEnergyPower S c).domain :=
  ⟨S.vac, (idealVacuumSource_vacuum_power S c.hbar 253).choose⟩

theorem idealColourQuadratic_vacuum_orthogonal (S : Sectors H) (c : Constants)
    (U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E) {A : Op H}
    (hA : IdealColourCoherentSymbol S U A)
    {X : Amp} (hX : Amplitude X)
    (hW : Amplitude (weightAmp (softConcentrationWeight c 255) X))
    (Ω : (idealColourEnergyPower S c).domain) (hΩ : (Ω : H.E) = S.vac) :
    ⟪S.vac, idealColourQuadratic S c U hX hW Ω⟫_ℂ = 0 := by
  have hOne : datedGapPower S 1 0 = 0 := by
    simpa only [zero_smul, pow_one] using idealColourPower_smul S 0 1 hX
  have hTwo : datedGapPower S 2 0 = 0 := by
    simpa only [zero_smul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      idealColourPower_smul S 0 2 hX
  have hd : S.expVec 0 ∈ (idealColourEnergyPower S c).domain := by
    rw [show S.expVec (0 : Amp) = (Ω : H.E) from hΩ.symm]
    exact Ω.property
  have hVac : (⟨S.expVec 0, hd⟩ : (idealColourEnergyPower S c).domain) = Ω :=
    Subtype.ext hΩ.symm
  have hOverlap : ⟪S.expVec 0, S.expVec 0⟫_ℂ = 1 := vacuum_unit (S.fock c.hbar)
  have h := idealColourQuadratic_symbol S c U hX hW hA zero_amplitude zero_amplitude hd
  rw [hVac, hOverlap, div_one] at h
  rw [show S.vac = S.expVec (0 : Amp) from rfl]
  simpa only [idealColourQuadraticSymbol, hOne, hTwo, map_zero, inner_zero_left,
    inner_zero_right, add_zero, zero_add] using h

end QG.Scalar.Dynamics.Radiation
