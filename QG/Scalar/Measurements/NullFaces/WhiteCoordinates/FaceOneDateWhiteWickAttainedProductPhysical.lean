import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedProducts
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickProductPhysical

/-! The real sampled limit represents the original attained compact physical pair. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels
open scoped ComplexConjugate
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace)

namespace QG.Scalar.Laboratory

set_option maxRecDepth 1024
set_option maxHeartbeats 800000

open private cauchyReadout_measurable from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickReadoutPrice

/-- The literal compact cut is square integrable after both exact readouts
and keeps its physical real tensor under the projection used by the samples. -/
theorem whiteWickAttainedCompact_realProduct_physical (c : Constants) (cut : ShearCut)
    (u : ℝ) (hu : 0 ≤ u) {c₀ c₁ ν R : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hν : 0 < ν) :
    ∀ᶠ K : ℝ in atTop, ∀ {ℓ L : ℝ},
      c₀*K^(3/2 : ℝ) ≤ ℓ → ℓ ≤ c₁*K^(3/2 : ℝ) → ν*K^(-1/4 : ℝ) ≤ L → L ≤ 1 →
      ∀ (g : ComponentSpace Component),
      (∀ t, MemLp (g t : Space3 → ℂ) 2 volume) →
      (∀ t, ∀ᵐ z ∂volume, R < ‖z‖ → g t z = 0) →
      ∀ (χ : Test), HasCompactSupport (χ : Space3 → ℝ) →
      let T (q : Plane) := whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q
      let J (q : Plane) (r s : Component) := whiteWickJointReal (fun p => T p r s) q
      let W (V : Plane → Component → Fibre) (i : SpinPair) (q : Plane) :=
        conj (whiteWickBilateralReadout c.hbar q (V q) i.1 i.2)
      (∀ i, MemLp (W T i) 2 whiteWickPlaneVolume) ∧
      ∀ b : WhiteBasis, physicalKernel b (packKernel (W J)) = physicalKernel b (packKernel (W T)) := by
  filter_upwards [whiteWickAttainedCompactSpectrum_hasBand c cut u hu hc₀ hc₁ hν (R := R)]
    with K hK
  intro ℓ L hLo hHi hL hL₁ g hg hgR χ hχ T J W
  have hT (r s : Component) :
      Measurable (fun q => T q r s) ∧ Integrable (fun q =>
        whiteWickReadoutWeight 0 q.1 * whiteWickReadoutWeight 0 q.2 * ‖T q r s‖ ^ 2)
        whiteWickPlaneVolume := by
    obtain ⟨M, hM, hMS, hEq⟩ := hK hLo hHi hL hL₁ g hg hgR χ hχ r s
    obtain ⟨_, _, _, _, _, _, hm, hi⟩ :=
      whiteWickPlaneMomentum_mask_product_readoutWeights χ χ hM hMS 0 0
    change Measurable (fun q => whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q r s) ∧
      Integrable (fun q => whiteWickReadoutWeight 0 q.1 * whiteWickReadoutWeight 0 q.2 *
        ‖whiteWickAttainedCompactSpectrum c cut u L K ℓ g χ q r s‖ ^ 2) whiteWickPlaneVolume
    exact ⟨hEq ▸ hm, by simp_rw [← hEq] at hi; exact hi⟩
  have hW (i : SpinPair) : MemLp (W T i) 2 whiteWickPlaneVolume := by
    have hm : Measurable (fun q => whiteWickBilateralReadout c.hbar q (T q) i.1 i.2) :=
      cauchyReadout_measurable c.hbar measurable_fst
        (fun r => cauchyReadout_measurable c.hbar measurable_snd (fun s => (hT r s).1) i.2) i.1
    have hPrice := whiteWickBilateralReadout_weighted_integral_le 0 0 c.hbar T
      (fun r s => (hT r s).1) (fun r s => ∫ q, whiteWickReadoutWeight 0 q.1 *
        whiteWickReadoutWeight 0 q.2 * ‖T q r s‖^2 ∂whiteWickPlaneVolume) i.1 i.2
      (fun r s => ⟨(hT r s).2, le_rfl⟩)
    have hi : Integrable (fun q => ‖whiteWickBilateralReadout c.hbar q (T q) i.1 i.2‖ ^ 2)
        whiteWickPlaneVolume := by
      simpa only [pow_zero, mul_one, one_pow, one_mul] using hPrice.1
    exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hi).star
  exact ⟨hW, fun b => whiteWickPhysicalKernel_jointReal_readout b c.hbar T hW⟩

end QG.Scalar.Laboratory
