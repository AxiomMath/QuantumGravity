import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickRealProductReadout

/-! Joint reflection leaves the physical real pair restriction unchanged. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalMarkedKernel

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 850000

open private whiteWickPlaneVolume_neg from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickRealProductWeights
open private physicalKernel_pair from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalContractedShellMembership
open private tensor tensor_mem from QG.Boson.PlaneSquare

theorem whiteWickJointReal_memLp {A : Plane → ℂ} (hA : MemLp A 2 whiteWickPlaneVolume) :
    MemLp (whiteWickJointReal A) 2 whiteWickPlaneVolume := by
  have hR := (hA.comp_measurePreserving whiteWickPlaneVolume_neg).star
  change MemLp (fun q => (A q + conj (A (-q))) / 2) 2 whiteWickPlaneVolume
  simpa only [Pi.add_apply, Pi.star_apply, Function.comp_apply, div_eq_mul_inv, Complex.star_def] using
    (hA.add hR).mul_const ((2 : ℂ)⁻¹)

private theorem jointReal_pair_integral (G : Plane → ℂ) (hG : MemLp G 2 whiteWickPlaneVolume)
    (y z : realFrameSpace) (i j : Component) :
    (∫ q, conj (whiteWickJointReal G q) * (frameRep y q.1 i * frameRep z q.2 j)
      ∂whiteWickPlaneVolume).re =
    (∫ q, conj (G q) * (frameRep y q.1 i * frameRep z q.2 j) ∂whiteWickPlaneVolume).re := by
  let P (q : Plane) := frameRep y q.1 i * frameRep z q.2 j
  let F (q : Plane) := conj (G q) * P q
  have hP : MemLp P 2 whiteWickPlaneVolume :=
    tensor_mem ((frameRep_real y).1.1 i) ((frameRep_real z).1.1 j)
  have hF : Integrable F whiteWickPlaneVolume := hG.star.integrable_mul hP
  have hFN : Integrable (fun q => conj (F (-q))) whiteWickPlaneVolume :=
    RCLike.conjCLE.toContinuousLinearMap.integrable_comp
      (whiteWickPlaneVolume_neg.integrable_comp_of_integrable hF)
  have hPmate : ∀ᵐ q ∂whiteWickPlaneVolume, conj (P (-q)) = P q := by
    have hy : ∀ᵐ k ∂volume, conj (frameRep y (-k) i) = frameRep y k i := by
      filter_upwards [(frameRep_real y).2] with k hk
      exact congrFun hk i
    have hz : ∀ᵐ k ∂volume, conj (frameRep z (-k) j) = frameRep z k j := by
      filter_upwards [(frameRep_real z).2] with k hk
      exact congrFun hk j
    have h₁ : Measure.QuasiMeasurePreserving Prod.fst whiteWickPlaneVolume
        (volume : Measure Space3) := Measure.quasiMeasurePreserving_fst
    have h₂ : Measure.QuasiMeasurePreserving Prod.snd whiteWickPlaneVolume
        (volume : Measure Space3) := Measure.quasiMeasurePreserving_snd
    have hY := h₁.ae hy
    have hZ := h₂.ae hz
    filter_upwards [hY, hZ] with q hq₁ hq₂
    simpa only [P, Prod.fst_neg, Prod.snd_neg, map_mul] using congrArg₂ (· * ·) hq₁ hq₂
  have hTo : (fun q => conj (whiteWickJointReal G q) * P q) =ᵐ[whiteWickPlaneVolume]
      fun q => (F q + conj (F (-q))) / 2 := by
    filter_upwards [hPmate] with q hq
    simp only [whiteWickJointReal, map_div₀, map_ofNat, map_add, starRingEnd_self_apply,
      F, map_mul, hq]
    ring
  have hReflect : (∫ q, F (-q) ∂whiteWickPlaneVolume) = ∫ q, F q ∂whiteWickPlaneVolume :=
    whiteWickPlaneVolume_neg.integral_comp (MeasurableEquiv.neg Plane).measurableEmbedding F
  rw [integral_congr_ae hTo, integral_div, integral_add hF hFN, integral_conj, hReflect]
  simp [F, P]

/-- Realification does not change the physical real Hilbert tensor represented
by a square-integrable Cartesian kernel, including when the Cartesian kernel
itself has a nonzero joint-odd part. -/
theorem whiteWickPhysicalKernel_jointReal (b : WhiteBasis) (G : SpinPair → Plane → ℂ)
    (hG : ∀ i, MemLp (G i) 2 whiteWickPlaneVolume) :
    physicalKernel b (packKernel (fun i => whiteWickJointReal (G i))) =
      physicalKernel b (packKernel G) := by
  refine tensor2_ext (E := realFrameSpace) fun y z => ?_
  let J (i : SpinPair) := whiteWickJointReal (G i)
  have hJ (i : SpinPair) : MemLp (J i) 2 whiteWickPlaneVolume := whiteWickJointReal_memLp (hG i)
  have h₁ := physicalKernel_pair b J hJ y z
  have h₂ := physicalKernel_pair b G hG y z
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => jointReal_pair_integral (G i) (hG i) y z i.1 i.2

/-- This form keeps the pointwise conjugation used by the installed shear
representative and identifies the physical tensor after joint realification. -/
theorem whiteWickPhysicalKernel_jointReal_readout (b : WhiteBasis) (h : ℝ)
    (V : Plane → Component → Fibre)
    (hV : ∀ i : SpinPair, MemLp
      (fun q => conj (whiteWickBilateralReadout h q (V q) i.1 i.2)) 2 whiteWickPlaneVolume) :
    physicalKernel b (packKernel (fun i q => conj (whiteWickBilateralReadout h q
      (fun r s => whiteWickJointReal (fun p => V p r s) q) i.1 i.2))) =
      physicalKernel b (packKernel (fun i q => conj
        (whiteWickBilateralReadout h q (V q) i.1 i.2))) := by
  let G (i : SpinPair) (q : Plane) := conj (whiteWickBilateralReadout h q (V q) i.1 i.2)
  have hEq (i : SpinPair) (q : Plane) :
      conj (whiteWickBilateralReadout h q
        (fun r s => whiteWickJointReal (fun p => V p r s) q) i.1 i.2) =
        whiteWickJointReal (G i) q := by
    rw [whiteWickBilateralReadout_jointReal]
    simp [whiteWickJointReal, G, map_ofNat]
  simp_rw [hEq]
  exact whiteWickPhysicalKernel_jointReal b G hV

end QG.Scalar.Laboratory
