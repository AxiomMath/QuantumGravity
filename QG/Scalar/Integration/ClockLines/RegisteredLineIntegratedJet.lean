import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetEstimate

/-! The integrated local jet and the registered complementary error on screen space. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel QG.Canonical.BH.FractionSymbol QG.Scalar.Fields QG.Scalar.Geometry
open ScalarModel.BH (Schedule)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem integrable_of_zero_outside_band {b : ℝ} {f : Space3 → ℝ} (hf : Continuous f)
    (hOutside : ∀ y ∉ closedBall (0 : Space3) b, f y = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => by
      by_contra hOutsideBall
      exact hy (hOutside y hOutsideBall)) isClosed_closedBall)

/-- Integrate the installed local jet at the original high-band screen label. -/
def lineIntegratedJet {s : Schedule} {j : ℕ} (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (x : screenSpace) : ℝ :=
  let w := signedFreeNativeHighEnergy (s.band j) x
  ∫ y, physicalTrace_installedExteriorWeight (nativeRadialScalarStage S₀) w y *
    regularEnergyCorrectionLocalJet U (physicalTrace_installedMeshEnergy S₀ hb y)
      (physicalTrace_translateNativeEnergy (s.band j) y) w

/-- The local-jet integral minus the uncompressed orbit germ is the
literal integrated complementary error near the incident screen label. -/
theorem lineIntegratedJet_germ {s : Schedule} {j : ℕ} (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (hU : ContDiff ℝ 2 U) (x : screenSpace)
    (J : SignedFreeNativeEnergy (s.band j) → ℝ)
    (hOrbit : (fun w => ∫ y, physicalTrace_installedExteriorWeight (nativeRadialScalarStage S₀) w y *
        U (physicalTrace_translateNativeEnergy (s.band j) y w))
      =ᶠ[𝓝 (signedFreeNativeHighEnergy (s.band j) x)] J)
    (hOutside : ∀ᶠ w in 𝓝 (signedFreeNativeHighEnergy (s.band j) x),
      ∀ y ∉ closedBall (0 : Space3) (s.band j),
        physicalTraceRegisteredJetIntegrand S₀ hb U w y = 0 ∧
        U (physicalTrace_translateNativeEnergy (s.band j) y w) = 0) :
    (fun v => lineIntegratedJet S₀ hb U v - J (signedFreeNativeHighEnergy (s.band j) v)) =ᶠ[𝓝 x]
      physicalTraceRegisteredJetDifference S₀ hb U := by
  let W := signedFreeNativeHighEnergy (s.band j)
  let P := physicalTrace_installedMeshEnergy S₀ hb
  let H := physicalTrace_translateNativeEnergy (s.band j)
  let A := physicalTrace_installedExteriorWeight (nativeRadialScalarStage S₀)
  have hW : Tendsto W (𝓝 x) (𝓝 (W x)) := W.continuous.continuousAt
  filter_upwards [hOrbit.comp_tendsto hW, hW.eventually hOutside] with v hv hExt
  let w := W v
  let jet (y : Space3) := A w y * regularEnergyCorrectionLocalJet U (P y) (H y) w
  let raw (y : Space3) := A w y * U (H y w)
  have hA : Continuous (A w) := (physicalTrace_installedExteriorWeight_continuous _ w).1
  have hP : Continuous (fun y => P y w) :=
    (physicalTrace_installedMeshEnergy_continuous S₀ hb).clm_apply continuous_const
  have hH : Continuous (fun y => H y w) :=
    (physicalTrace_translateNativeEnergy_continuous (s.band j)).clm_apply continuous_const
  have hU' := hU.continuous_fderiv (by decide : (2 : ℕ∞ω) ≠ 0)
  have hValue : Continuous (fun y => U (P y w)) := hU.continuous.comp hP
  have hSlope : Continuous (fun y => fderiv ℝ U (P y w) (H y w - P y w)) :=
    (hU'.comp hP).clm_apply (hH.sub hP)
  have hJet : Continuous jet := by
    have hJetEq : jet = A w * ((fun y => U (P y w)) +
        fun y => fderiv ℝ U (P y w) (H y w - P y w)) := by
      funext y
      simp only [jet, regularEnergyCorrectionLocalJet, Pi.mul_apply, Pi.add_apply, sub_apply]
    rw [hJetEq]
    exact hA.mul (hValue.add hSlope)
  have hRaw : Continuous raw := hA.mul (hU.continuous.comp hH)
  have hDiff (y : Space3) : physicalTraceRegisteredJetIntegrand S₀ hb U w y = jet y - raw y := by
    simp only [physicalTraceRegisteredJetIntegrand, A, P, H, jet, raw, mul_sub]
  have hRawOutside (y : Space3) (hy : y ∉ closedBall 0 (s.band j)) : raw y = 0 := by
    have hZero : U (H y w) = 0 := (hExt y hy).2
    change A w y * U (H y w) = 0
    rw [hZero, mul_zero]
  have hJetOutside (y : Space3) (hy : y ∉ closedBall 0 (s.band j)) : jet y = 0 :=
    (sub_eq_zero.mp ((hDiff y).symm.trans (hExt y hy).1)).trans (hRawOutside y hy)
  have hJetInt := integrable_of_zero_outside_band hJet hJetOutside
  have hRawInt := integrable_of_zero_outside_band hRaw hRawOutside
  change (∫ y, raw y) = J w at hv
  change (∫ y, jet y) - J w = ∫ y, physicalTraceRegisteredJetIntegrand S₀ hb U w y
  rw [← hv, ← integral_sub hJetInt hRawInt]
  exact integral_congr_ae (.of_forall fun y => (hDiff y).symm)

end QG.Scalar.Integration.RegisteredClockBlocks
