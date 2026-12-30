import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPhysicalProducts

/-! Real momentum weights pass through the physical pair restriction. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace QG.ScalarModel QG.Boson
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalMarkedProjection
open QG.Scalar.Evaporation.TerminalMarkedKernel (tensor2_ext)

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open private map2_pair physicalKernel_pair from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership

/-- A real momentum multiplier on each slot commutes with restriction to
the original two-particle Hilbert tensor. The adjoint representatives are
specified almost everywhere in their respective one-leg Lebesgue spaces. -/
theorem whiteWickPhysicalPair_mapWeight (b : WhiteBasis) (B C : realFrameSpace →L[ℝ] realFrameSpace)
    (w v : Space3 → ℝ)
    (hB : ∀ y, frameRep (B.adjoint y) =ᵐ[volume] fun p => (w p : ℂ) • frameRep y p)
    (hC : ∀ z, frameRep (C.adjoint z) =ᵐ[volume] fun p => (v p : ℂ) • frameRep z p)
    (F : SpinPair → Plane → ℂ) (hF : ∀ i, MemLp (F i) 2 whiteWickPlaneVolume)
    (hWF : ∀ i, MemLp (fun q => (w q.1 : ℂ) * (v q.2 : ℂ) * F i q) 2 whiteWickPlaneVolume) :
    map2 B C (physicalKernel b (packKernel F)) =
      physicalKernel b (packKernel (fun i q => (w q.1 : ℂ) * (v q.2 : ℂ) * F i q)) := by
  apply tensor2_ext
  intro y z
  let WF (i : SpinPair) (q : Plane) : ℂ := (w q.1 : ℂ) * (v q.2 : ℂ) * F i q
  have hLeft := (map2_pair B C (physicalKernel b (packKernel F)) y z).trans
    (physicalKernel_pair b F hF (B.adjoint y) (C.adjoint z))
  have hRight := physicalKernel_pair b WF hWF y z
  refine hLeft.trans ((congrArg Complex.re ?_).trans hRight.symm)
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  have h₁ : Measure.QuasiMeasurePreserving Prod.fst (volume : Measure Plane) (volume : Measure Space3) :=
    Measure.quasiMeasurePreserving_fst
  have h₂ : Measure.QuasiMeasurePreserving Prod.snd (volume : Measure Plane) (volume : Measure Space3) :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [h₁.ae (hB y), h₂.ae (hC z)] with q hy hz
  rw [hy, hz]
  simp only [WF, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
  ring

/-- With these same multipliers the physical distance is bounded by the
weighted squared Cartesian distance on product Lebesgue measure. -/
theorem whiteWickPhysicalPair_weighted_sub_sq_le (b : WhiteBasis)
    (B C : realFrameSpace →L[ℝ] realFrameSpace) (w v : Space3 → ℝ)
    (hB : ∀ y, frameRep (B.adjoint y) =ᵐ[volume] fun p => (w p : ℂ) • frameRep y p)
    (hC : ∀ z, frameRep (C.adjoint z) =ᵐ[volume] fun p => (v p : ℂ) • frameRep z p)
    {F G : SpinPair → Plane → ℂ}
    (hF : ∀ i, MemLp (F i) 2 whiteWickPlaneVolume)
    (hG : ∀ i, MemLp (G i) 2 whiteWickPlaneVolume)
    (hWF : ∀ i, MemLp (fun q => (w q.1 : ℂ) * (v q.2 : ℂ) * F i q) 2 whiteWickPlaneVolume)
    (hWG : ∀ i, MemLp (fun q => (w q.1 : ℂ) * (v q.2 : ℂ) * G i q) 2 whiteWickPlaneVolume) :
    ‖map2 B C (physicalKernel b (packKernel F) - physicalKernel b (packKernel G))‖ ^ 2 ≤
      ∑ i, ∫ q, (w q.1 * v q.2)^2 * ‖F i q - G i q‖ ^ 2 ∂whiteWickPlaneVolume := by
  let L := map2 B C
  let X := physicalKernel b (packKernel F)
  let Y := physicalKernel b (packKernel G)
  have h₁ := whiteWickPhysicalPair_mapWeight b B C w v hB hC F hF hWF
  have h₂ := whiteWickPhysicalPair_mapWeight b B C w v hB hC G hG hWG
  have hEq := (L.map_sub X Y).trans (congrArg₂ (fun S T : Tensor2 realFrameSpace => S - T) h₁ h₂)
  have hBound := whiteWickPhysicalPair_sub_sq_le b hWF hWG
  refine (congrArg (fun T : Tensor2 realFrameSpace => ‖T‖ ^ 2) hEq).trans_le (hBound.trans_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    dsimp only
    rw [← mul_sub]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end QG.Scalar.Laboratory
