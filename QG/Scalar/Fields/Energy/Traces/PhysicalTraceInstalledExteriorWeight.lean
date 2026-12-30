import QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates

/-! The exterior probe weight and its derivative on the full native chart. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry NativeAperture
open ScalarModel.BH (Schedule units)
open private pair_toAmp_left from QG.Scalar.Geometry.Flow.ReadingFirst
open private translated_rep_energy_valid from QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledJetCoordinates
open private normAmp_translate_exact amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {s : Schedule} {j : ℕ}

private abbrev ProbeIndex (S : Stage s j) := Fin S.count × Bool
private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private def energyProbeRead (S : Stage s j) (i : ProbeIndex S) (y : Space3) : E s j →L[ℝ] ℝ :=
  let L := ((innerSL ℂ (ampLp (toAmp units (S.probe i.1)))).restrictScalars ℝ).comp
    (LinearMap.range (signedFreeNativeEnergyRead (s.band j))).subtypeL
  (physicalTraceQuadrature i.2).comp (L.comp (physicalTrace_translateNativeEnergy (s.band j) y))

private theorem energyProbeRead_continuous (S : Stage s j) (i : ProbeIndex S) :
    Continuous (energyProbeRead S i) :=
  continuous_const.clm_comp (continuous_const.clm_comp (physicalTrace_translateNativeEnergy_continuous _))

private theorem energyProbeRead_norm (S : Stage s j) (i : ProbeIndex S) (y : Space3) :
    ‖energyProbeRead S i y‖ ≤ registeredTraceProbePrice S := by
  apply opNorm_le_bound _ (registeredTraceProbePrice_nonneg S)
  intro z
  let g := toAmp units (S.probe i.1)
  have hg := annular_toAmp (c := units) (S.probes i.1).1
  let v := physicalTrace_translateNativeEnergy (s.band j) y z
  change ‖physicalTraceQuadrature i.2 ⟪ampLp g, (v : RealFrameAmbient)⟫_ℂ‖ ≤ _
  refine ((physicalTraceQuadrature i.2).le_opNorm _).trans ?_
  refine (mul_le_mul (physicalTraceQuadrature_norm _) (norm_inner_le_norm _ _)
    (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul, ampLp_norm hg]
  exact mul_le_mul ((registeredTraceProbePrice_bound S).2 i.1).2.1
    (by
      change ‖v‖ ≤ ‖z‖
      simpa only [one_mul] using le_of_opNorm_le _ (physicalTrace_translateNativeEnergy_norm _ y) z)
    (norm_nonneg _) (registeredTraceProbePrice_nonneg S)

private theorem energyProbeRead_eq (S : Stage s j) (i : ProbeIndex S) (y : Space3) (z : E s j) :
    energyProbeRead S i y z = physicalTraceProbe S i y (signedFreeNativeEnergyRep z) := by
  let g := toAmp units (S.probe i.1)
  change physicalTraceQuadrature i.2 ⟪ampLp g,
    (physicalTrace_translateNativeEnergy (s.band j) y z : RealFrameAmbient)⟫_ℂ = _
  rw [physicalTrace_translateNativeEnergy_read,
    ampLp_inner (annular_toAmp (c := units) (S.probes i.1).1) (translated_rep_energy_valid y z)]
  unfold physicalTraceProbe
  congr 1
  rw [pair_toAmp_left]
  exact realFrame_pair_congr EventuallyEq.rfl (toAmp_toEnergy units _)

section Generic
variable {X Y ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

private def probePower (L : ι → Y → X →L[ℝ] ℝ) (z : X) (y : Y) : ℝ :=
  ∑ i, (L i y z) ^ 2

private def probePowerDerivative (L : ι → Y → X →L[ℝ] ℝ) (z : X) (y : Y) : X →L[ℝ] ℝ :=
  ∑ i, (2 * L i y z) • L i y

private theorem probeQuartic_continuous [TopologicalSpace Y]
    (L : ι → Y → X →L[ℝ] ℝ) (hL : ∀ i, Continuous (L i)) (z : X) :
    Continuous (fun y => probePower L z y ^ 2) ∧
      Continuous (fun y => (2 * probePower L z y) • probePowerDerivative L z y) := by
  have hRead (i : ι) := (hL i).clm_apply (continuous_const (y := z))
  have hPow : Continuous (probePower L z) := continuous_finsetSum _ fun i _ => (hRead i).pow _
  refine ⟨hPow.pow _, (continuous_const.mul hPow).smul ?_⟩
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul (hRead i)).smul (hL i)

private theorem probeQuartic_price (L : ι → Y → X →L[ℝ] ℝ) (z : X) (y : Y)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ i, ‖L i y‖ ≤ K) :
    let C := (Fintype.card ι : ℝ) * K ^ 2
    ‖probePower L z y ^ 2‖ ≤ C ^ 2 * ‖z‖ ^ 4 ∧
      ‖(2 * probePower L z y) • probePowerDerivative L z y‖ ≤ 4 * C ^ 2 * ‖z‖ ^ 3 := by
  intro C
  have hPrice (i : ι) : ‖L i y z‖ ≤ K * ‖z‖ := le_of_opNorm_le _ (hL i) z
  have hA₀ : 0 ≤ probePower L z y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : ‖probePower L z y‖ ≤ C * ‖z‖ ^ 2 := by
    rw [Real.norm_of_nonneg hA₀, probePower]
    calc
      _ ≤ ∑ _i : ι, (K * ‖z‖) ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hPrice i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]; dsimp only [C]; ring
  have hTwo : ‖(2 : ℝ)‖ = 2 := by norm_num
  have hDA : ‖probePowerDerivative L z y‖ ≤ 2 * C * ‖z‖ := by
    rw [probePowerDerivative]
    calc
      _ ≤ ∑ i : ι, ‖(2 * L i y z) • L i y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, (2 * (K * ‖z‖)) * K := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, norm_mul, hTwo]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hPrice i) (by norm_num))
          (hL i) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [C]; ring
  refine ⟨?_, ?_⟩
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq (by ring)
  · rw [norm_smul, norm_mul, hTwo]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hDA
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Generic

private theorem probePower_hasFDerivAt (S : Stage s j) (z : E s j) (y : Space3) :
    HasFDerivAt (fun w => probePower (energyProbeRead S) w y) (probePowerDerivative (energyProbeRead S) z y) z := by
  unfold probePower probePowerDerivative
  apply HasFDerivAt.fun_sum
  intro i _
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, two_nsmul, two_mul] using ((energyProbeRead S i y).hasFDerivAt.pow 2)

private theorem probePower_eq (S : Stage s j) (z : E s j) (y : Space3) :
    probePower (energyProbeRead S) z y = regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z)) := by
  simp only [probePower, energyProbeRead_eq, regularEnergyProbePower, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [physicalTraceProbe, physicalTraceQuadrature, Bool.false_eq_true, ↓reduceIte,
    Complex.reCLM_apply, Complex.imCLM_apply, Fintype.sum_bool, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The exterior weight is the square of the probe power on the original
translated input, without applying the mesh projection to any probe factor. -/
def physicalTrace_installedExteriorWeight (S : Stage s j) (z : E s j) (y : Space3) : ℝ :=
  probePower (energyProbeRead S) z y ^ 2

def physicalTrace_installedExteriorWeightDerivative (S : Stage s j) (z : E s j) (y : Space3) : E s j →L[ℝ] ℝ :=
  (2 * probePower (energyProbeRead S) z y) • probePowerDerivative (energyProbeRead S) z y

theorem physicalTrace_installedExteriorWeight_read (S : Stage s j) (z : E s j) (y : Space3) :
    physicalTrace_installedExteriorWeight S z y =
      regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z)) ^ 2 :=
  congrArg (· ^ 2) (probePower_eq S z y)

theorem physicalTrace_installedExteriorWeight_hasFDerivAt (S : Stage s j) (z : E s j) (y : Space3) :
    HasFDerivAt (fun w => physicalTrace_installedExteriorWeight S w y)
      (physicalTrace_installedExteriorWeightDerivative S z y) z := by
  simpa only [physicalTrace_installedExteriorWeight, physicalTrace_installedExteriorWeightDerivative,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, two_nsmul, two_mul] using (probePower_hasFDerivAt S z y).pow 2

theorem physicalTrace_installedExteriorWeight_continuous (S : Stage s j) (z : E s j) :
    Continuous (physicalTrace_installedExteriorWeight S z) ∧
      Continuous (physicalTrace_installedExteriorWeightDerivative S z) := by
  exact probeQuartic_continuous (energyProbeRead S) (energyProbeRead_continuous S) z

/-- Both exterior factors in the integrated estimate pay the same fixed
probe price, with degree four in the label and degree three in its derivative. -/
theorem physicalTrace_installedExteriorWeight_price (S : Stage s j) (z : E s j) (y : Space3) :
    let C := 2 * (S.count : ℝ) * registeredTraceProbePrice S ^ 2
    ‖physicalTrace_installedExteriorWeight S z y‖ ≤ C ^ 2 * ‖z‖ ^ 4 ∧
      ‖physicalTrace_installedExteriorWeightDerivative S z y‖ ≤ 4 * C ^ 2 * ‖z‖ ^ 3 := by
  intro C
  have hCount : (Fintype.card (ProbeIndex S) : ℝ) = 2 * (S.count : ℝ) := by
    simp [ProbeIndex, Fintype.card_prod, mul_comm]
  simpa only [hCount, C, physicalTrace_installedExteriorWeight, physicalTrace_installedExteriorWeightDerivative] using probeQuartic_price (energyProbeRead S) z y
    (registeredTraceProbePrice_nonneg S) (fun i => energyProbeRead_norm S i y)

end QG.Scalar.Fields
