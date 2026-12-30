import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedMeanActualIncrement

/-! The literal order-20 price bounds the zero harmonic of the packed rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutWaveCos_ae cutRadialSymbol from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

set_option maxRecDepth 5500
set_option maxHeartbeats 7000000

/-- Restrict the Fourier rate difference to the phase-zero section
of the very same pair of packed time velocities. -/
theorem CarrierReopenedReducedInputs.rate_zero_difference_le {c : Constants}
    {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
    {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W} (R : CarrierReopenedReducedInputs E)
    (j : ReducedComponent) (old : CylinderL2) (V : ModeDensity)
    (hOld : ⇑old =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    {D : ℝ≥0∞} (hΔ : modeSourceNorm 20 1 (E.rate (0,j) - V) ≤ D) :
    eLpNorm (fun k => (R.velocity (0,j) - old) (0,k)) 1 volume ≤ D := by
  have hEq : ⇑(R.velocity (0,j) - old) =ᵐ[phaseFrequencyMeasure]
      fun p => (E.rate (0,j) - V) p.1 p.2 := by
    filter_upwards [Lp.coeFn_sub (R.velocity (0,j)) old,R.rate_ae (0,j),hOld] with p hp hNew hV
    simp only [hp,Pi.sub_apply,hNew,hV]
  rw [eLpNorm_congr_ae (cylinder_ae_section hEq 0)]
  refine le_trans ?_ ((modeSourceNorm_order_mono (by decide : 0 ≤ 20) 1 _).trans hΔ)
  have hBound := ENNReal.le_tsum
    (f := fun l => eLpNorm (weightedMode 0 (E.rate (0,j) - V) l) 1 volume) 0
  have he : weightedMode 0 (E.rate (0,j) - V) 0 = (E.rate (0,j) - V) 0 := by
    funext k
    simp [weightedMode,auxModeWeight]
  rw [he] at hBound
  exact hBound

/-- The velocity response already includes the supplied cutoff. -/
theorem cylinderCutWaveCos_cut_entrance (Q : ℝ) (n : ℕ) (s : ℝ) (v : CylinderL2) :
    cylinderCutWaveCos Q n s (cylinderCut n v) = cylinderCutWaveCos Q n s v := by
  apply Lp.ext
  filter_upwards [cylinderCutWaveCos_ae Q n s (cylinderCut n v),
    cylinderCutWaveCos_ae Q n s v, cylinderCut_ae n v] with p hp1 hp2 hp3
  classical
  by_cases hp : p ∈ cylinderCutSet n <;> simp [hp1,hp2,hp3,cutRadialSymbol,hp]

/-- The position response already includes the supplied cutoff. -/
theorem cylinderCutWaveSine_cut_entrance (Q : ℝ) (n : ℕ) (s : ℝ) (v : CylinderL2) :
    cylinderCutWaveSine Q n s (cylinderCut n v) = cylinderCutWaveSine Q n s v := by
  apply Lp.ext
  filter_upwards [cylinderCutWaveSine_ae Q n s (cylinderCut n v),
    cylinderCutWaveSine_ae Q n s v, cylinderCut_ae n v] with p hp1 hp2 hp3
  classical
  by_cases hp : p ∈ cylinderCutSet n <;> simp [hp1,hp2,hp3,cutRadialSymbol,hp]

end QG.Scalar.Geometry.AuxiliaryPrice
