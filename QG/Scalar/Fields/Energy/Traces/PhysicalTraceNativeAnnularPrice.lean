import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarBankThrough

/-! The original annular multiplier prices also apply to the
unprojected upper-band argument. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open NativeStageDifferentiation
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private energy_coord_valid from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeEnergyRep

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}
private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private def nativeAnnularRead (S : Stage s j) :
    E s j →L[ℝ] (Fin S.count → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    ((innerSL ℂ (ampLp (toAmp units (S.probe i)))).restrictScalars ℝ).comp
      (LinearMap.range (signedFreeNativeEnergyRead (s.band j))).subtypeL

private theorem nativeAnnularRead_apply (S : Stage s j) (z : E s j) (i : Fin S.count) :
    nativeAnnularRead S z i = pairAmp (S.probe i) (signedFreeNativeEnergyRep z) := by
  let p := toAmp units (S.probe i)
  let v := signedFreeNativeEnergyRep z
  have hp := annular_toAmp (c := units) (S.probes i).1
  have hRep : ampLp (toEnergy units v) = (z : RealFrameAmbient) :=
    (ampLp_congr (signedFreeNativeEnergyRep_energy_valid z) (energy_coord_valid z)
      (signedFreeNativeEnergyRep_energy z)).trans (frameRep_ext (frameRep_ampLp (energy_coord_valid z)))
  change ⟪ampLp p, (z : RealFrameAmbient)⟫_ℂ = _
  rw [← hRep, ampLp_inner hp (signedFreeNativeEnergyRep_energy_valid z), pair_toAmp_left]
  exact realFrame_pair_congr EventuallyEq.rfl (toAmp_toEnergy units v)

private theorem nativeAnnularRead_norm (S : Stage s j) :
    ‖nativeAnnularRead S‖ ≤ nativeCollarProbePrice S := by
  classical
  have hK := nativeCollarProbePrice_nonneg S
  apply opNorm_le_bound _ hK
  intro z
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).mpr
  intro i
  let p := toAmp units (S.probe i)
  have hp := annular_toAmp (c := units) (S.probes i).1
  change ‖⟪ampLp p, (z : RealFrameAmbient)⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [ampLp_norm hp]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun q => normAmp (toAmp units (S.probe q))) (fun q _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
    (norm_nonneg _)

/-- The selected collar's original multiplier price bounds the same
annular multiplier on the full upper band, at the same energy cap. -/
theorem physicalTrace_nativeAnnularMultiplier_price (S : Stage s j) {M : ℝ}
    (C : NativeCollarBankCostThrough 2 S M) (n : ℕ) (hn : n ≤ 2) (z : E s j) (hz : ‖z‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun w => S.cutoff (physicalTraceNativeAnnularPower S w) /
      physicalTraceNativeAnnularPower S w ^ 2) z‖ ≤ C.multiplier * (nativeCollarProbePrice S) ^ n := by
  let L := nativeAnnularRead S
  let G (u : Fin S.count → ℂ) := S.cutoff (nativeCollarProbePower u) / nativeCollarProbePower u ^ 2
  have hG : ContDiff ℝ n G :=
    (cutoff_div_sq_contDiff S n).comp (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  have hEq : (fun w => S.cutoff (physicalTraceNativeAnnularPower S w) /
      physicalTraceNativeAnnularPower S w ^ 2) = G ∘ L := by
    have hPow (w : E s j) : physicalTraceNativeAnnularPower S w = nativeCollarProbePower (L w) := by
      simp only [physicalTraceNativeAnnularPower, nativeCollarProbePower, regularEnergyProbePower,
        L, nativeAnnularRead_apply]
    funext w
    simp only [hPow, G, Function.comp_apply]
  have hL := nativeAnnularRead_norm S
  have hLz : ‖L z‖ ≤ nativeCollarProbePrice S * M :=
    (L.le_opNorm z).trans (mul_le_mul hL hz (norm_nonneg _) (nativeCollarProbePrice_nonneg S))
  rw [hEq, L.iteratedFDeriv_comp_right hG z le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (C.multiplierJet n hn _ hLz) (pow_le_pow_left₀ (norm_nonneg _) hL n)
    (by positivity) C.multiplierNonneg

end QG.Scalar.Fields
