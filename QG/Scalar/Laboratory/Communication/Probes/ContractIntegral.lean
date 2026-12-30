import QG.Scalar.Laboratory.Communication.Probes.ProjectedLeg
import QG.Boson.TripleBound

/-! The internal line on the physical projection, with independent exterior labels. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open Boson.TensorTests
open private screenCoordinate_norm_le_one from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideWeight
open private tensor_mem from QG.Boson.PlaneSquare

private def contractIntegrand (L D : MomentumPair → ℂ) (f g : Space3 → ℂ)
    (a b : Component) (p : MomentumPair × Space3) : ℂ :=
  L (p.1.1,p.2) * D (p.1.2,p.2) * screenCoordinate b p.2 a * (f p.1.1 * g p.1.2)

private theorem contract_integrand_integrable {L D : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) (hD : MemLp D 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : Component) :
    Integrable (contractIntegrand L D f g a b)
      ((volume : Measure MomentumPair).prod (volume : Measure Space3)) := by
  rw [Measure.volume_eq_prod]
  let μ : Measure Space3 := volume
  let M (p : MomentumPair) := f p.1 * g p.2
  have hL' : MemLp L 2 (μ.prod μ) := by
    rw [← Measure.volume_eq_prod]
    exact hL
  have hD' : MemLp D 2 (μ.prod μ) := by
    rw [← Measure.volume_eq_prod]
    exact hD
  have hM : MemLp M 2 (μ.prod μ) := by
    rw [← Measure.volume_eq_prod]
    exact tensor_mem hf hg
  have hZMeas : AEStronglyMeasurable (contractIntegrand L D f g a b) ((μ.prod μ).prod μ) :=
    (((hL'.aestronglyMeasurable.comp_quasiMeasurePreserving triple_fst_quasiMeasurePreserving).mul
      (hD'.aestronglyMeasurable.comp_quasiMeasurePreserving triple_snd_quasiMeasurePreserving)).mul
      ((measurable_screenCoordinate b a).aestronglyMeasurable.comp_snd)).mul
      hM.aestronglyMeasurable.comp_fst
  refine (triple_bound hL' hD' hM hZMeas (Eventually.of_forall fun p => ?_)).1
  simp only [contractIntegrand, M, norm_mul]
  calc
    _ = (‖f p.1.1‖ * ‖g p.1.2‖ * ‖L (p.1.1,p.2)‖ * ‖D (p.1.2,p.2)‖) *
      ‖screenCoordinate b p.2 a‖ := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (screenCoordinate_norm_le_one b a p.2)

theorem contract_integral {L D : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) (hD : MemLp D 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : Component) :
    (∫ k, (∫ x, L (x,k) * f x) * (∫ y, D (y,k) * g y) * screenCoordinate b k a) =
      ∫ p : MomentumPair, (∫ k, L (p.1,k) * D (p.2,k) * screenCoordinate b k a) *
        f p.1 * g p.2 := by
  let Z := contractIntegrand L D f g a b
  have hZ : Integrable Z ((volume : Measure MomentumPair).prod (volume : Measure Space3)) :=
    contract_integrand_integrable hL hD hf hg a b
  calc
    _ = ∫ p, Z p ∂(volume : Measure MomentumPair).prod (volume : Measure Space3) := by
      rw [integral_prod_symm _ hZ]
      apply integral_congr_ae
      refine Eventually.of_forall fun k => ?_
      let U (x : Space3) := L (x,k) * f x
      let V (y : Space3) := D (y,k) * g y
      have hEq (p : MomentumPair) : Z (p,k) = U p.1 * V p.2 * screenCoordinate b k a := by
        simp only [Z, contractIntegrand, U, V]
        ring
      simp_rw [hEq]
      rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul]
    _ = _ := by
      rw [integral_prod _ hZ]
      simp_rw [Z, contractIntegrand, integral_mul_const, mul_assoc]

theorem contract_integrable {L D : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) (hD : MemLp D 2 volume)
    {f g : Space3 → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (a b : Component) :
    Integrable (fun p : MomentumPair => (∫ k, L (p.1,k) * D (p.2,k) * screenCoordinate b k a) *
        f p.1 * g p.2) := by
  have hZ := contract_integrand_integrable hL hD hf hg a b
  have h := hZ.integral_prod_left
  simp only [contractIntegrand, integral_mul_const] at h
  simpa only [mul_assoc] using h

end QG.Scalar.Measurements.Laboratory
