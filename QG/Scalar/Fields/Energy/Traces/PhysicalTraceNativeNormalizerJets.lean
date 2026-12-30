import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationExterior
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationOrbit
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeAnnularPrice
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProbePrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitSymbol

/-! Smoothness and fixed-strip prices for the original upper-band normalizer. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule units)
open private stage_probePower_translation_integral probe_product_integral_le_energy from
  QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private fitRep_scalar_energy_eq from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeFitSymbol
open private nativeAnnularRead nativeAnnularRead_apply nativeAnnularRead_norm from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeAnnularPrice
open private nativeAnnular_uniform_lt from QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationExterior
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000

variable {s : Schedule} {j : ℕ}
private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private def upperNormalizerProfile (S : Stage s j) (u : Fin S.count → ℂ) : ℝ :=
  S.cutoff (nativeCollarProbePower u)

private theorem upperNormalizerProfile_smooth (S : Stage s j) (n : ℕ) :
    ContDiff ℝ n (upperNormalizerProfile S) :=
  (S.cutoffStep.2.1 n).comp (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)

private theorem upperNormalizerProfile_value (S : Stage s j) (u : Fin S.count → ℂ) :
    ‖upperNormalizerProfile S u‖ ≤ 1 := by
  let a := nativeCollarProbePower u
  change ‖S.cutoff a‖ ≤ 1
  rw [Real.norm_of_nonneg (stage_cutoff_nonnegative S a)]
  exact (S.cutoffStep.2.2.1 (le_max_right (2 * S.edge) a)).trans_eq
    (S.cutoffStep.2.2.2.2 _ (le_max_left _ _))

private def integralOfBounded (μ : Measure Space3) [IsFiniteMeasure μ] : Lp ℝ ⊤ μ →L[ℝ] ℝ :=
  let L : Lp ℝ ⊤ μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ y, f y ∂μ
      map_add' := fun f g => by
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        exact integral_add ((Lp.memLp f).integrable (by simp)) ((Lp.memLp g).integrable (by simp))
      map_smul' := fun t f => by
        rw [integral_congr_ae (Lp.coeFn_smul t f)]
        exact integral_smul t f }
  L.mkContinuous (μ.real univ) fun f => by
    have hLp := ae_le_lpNorm_exponent_top (Lp.memLp f)
    have hNorm : lpNorm (⇑f) ⊤ μ = ‖f‖ := by
      rw [← toReal_eLpNorm, Lp.norm_def]
    have h := norm_integral_le_of_norm_le_const (by simpa only [hNorm] using hLp)
    change ‖∫ y, f y ∂μ‖ ≤ _
    simpa only [mul_comm] using h

private theorem integralOfBounded_norm (μ : Measure Space3) [IsFiniteMeasure μ] :
    ‖integralOfBounded μ‖ ≤ μ.real univ := by
  apply opNorm_le_bound _ ENNReal.toReal_nonneg
  intro f
  change ‖∫ y, f y ∂μ‖ ≤ _
  have hLp := ae_le_lpNorm_exponent_top (Lp.memLp f)
  rw [← toReal_eLpNorm, ← Lp.norm_def] at hLp
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const hLp

private theorem nativeNormalizer_profile (S : Stage s j) (y : Space3) (z : E s j) :
    upperNormalizerProfile S (nativeAnnularRead S (physicalTrace_translateNativeEnergy (s.band j) y z)) =
      S.cutoff (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))) := by
  unfold upperNormalizerProfile nativeCollarProbePower
  simp only [nativeAnnularRead_apply]
  change S.cutoff (physicalTraceNativeAnnularPower S (physicalTrace_translateNativeEnergy (s.band j) y z)) = _
  rw [physicalTrace_nativeAnnularPower_upper, regularEnergyProbePower_eq_stage]

private theorem normalizer_restrict_jets (S : Stage s j) (μ : Measure Space3) [IsFiniteMeasure μ]
    (B : ℕ → ℝ) (hB : ∀ n ≤ 2, ∀ u, ‖iteratedFDeriv ℝ n (upperNormalizerProfile S) u‖ ≤ B n) :
    let f (z : E s j) := ∫ y, S.cutoff
      (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))) ∂μ
    ContDiff ℝ 2 f ∧ ∀ n ≤ 2, ∀ z,
      ‖iteratedFDeriv ℝ n f z‖ ≤ μ.real univ * (B n * nativeCollarProbePrice S ^ n) := by
  intro f
  let Q (y : Space3) := (nativeAnnularRead S).comp (physicalTrace_translateNativeEnergy (s.band j) y)
  have hQCont : Continuous Q :=
    continuous_const.clm_comp (physicalTrace_translateNativeEnergy_continuous _)
  have hQ (y : Space3) : ‖Q y‖ ≤ nativeCollarProbePrice S :=
    (opNorm_comp_le _ _).trans ((mul_le_mul (nativeAnnularRead_norm S)
      (physicalTrace_translateNativeEnergy_norm _ y)
      (norm_nonneg (physicalTrace_translateNativeEnergy (s.band j) y)) (nativeCollarProbePrice_nonneg S)).trans_eq
      (mul_one _))
  have hLp (z : E s j) : MemLp (fun y => upperNormalizerProfile S (Q y z)) ⊤ μ :=
    memLp_top_of_bound (((upperNormalizerProfile_smooth S 0).continuous.comp
      (hQCont.clm_apply continuous_const)).aestronglyMeasurable) 1
      (.of_forall fun y => upperNormalizerProfile_value S (Q y z))
  let c (z : E s j) := (hLp z).toLp (fun y => upperNormalizerProfile S (Q y z))
  obtain ⟨hc, hPrice⟩ := physicalTrace_projectedLp_jets 2 (upperNormalizerProfile S)
    (upperNormalizerProfile_smooth S 2) Q (hQCont.comp_aestronglyMeasurable aestronglyMeasurable_id)
    (nativeCollarProbePrice_nonneg S) hQ B hB (fun z => (hLp z).coeFn_toLp)
  have hEq : f = integralOfBounded μ ∘ c := by
    funext z
    change (∫ y, _ ∂μ) = ∫ y, c z y ∂μ
    apply integral_congr_ae
    filter_upwards [(hLp z).coeFn_toLp] with y hy
    exact (nativeNormalizer_profile S y z).symm.trans hy.symm
  rw [hEq]
  refine ⟨(integralOfBounded μ).contDiff.comp hc, fun n hn z => ?_⟩
  exact ((integralOfBounded μ).norm_iteratedFDeriv_comp_left hc.contDiffAt
    (by exact_mod_cast hn)).trans (mul_le_mul (integralOfBounded_norm μ) (hPrice n hn z)
      (norm_nonneg _) ENNReal.toReal_nonneg)

private theorem normalizer_compact_jets (S : Stage s j) {z : E s j} {K : Set Space3} {M : ℝ}
    (C : NativeCollarBankCostThrough 2 S M) (hK : IsCompact K)
    (hOut : ∀ᶠ w in 𝓝 z, ∀ y ∉ K,
      probePower S.probe (DS.translate y (signedFreeNativeEnergyRep w)) ≤ S.edge) :
    ContDiffAt ℝ 2 (physicalTraceNativeNormalizer S) z ∧
      ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (physicalTraceNativeNormalizer S) z‖ ≤
        volume.real K * ((if n = 0 then 1 else C.aperture) * nativeCollarProbePrice S ^ n) := by
  let μ := volume.restrict K
  let hμ : IsFiniteMeasure μ := ⟨Measure.restrict_apply_univ K ▸ hK.measure_lt_top⟩
  let B (n : ℕ) := if n = 0 then 1 else C.aperture
  have hB (n : ℕ) (hn : n ≤ 2) (u : Fin S.count → ℂ) :
      ‖iteratedFDeriv ℝ n (upperNormalizerProfile S) u‖ ≤ B n := by
    cases n with
    | zero => simpa [B, norm_iteratedFDeriv_zero] using upperNormalizerProfile_value S u
    | succ n => exact C.apertureJet _ (Nat.succ_pos _) hn u
  let f (w : E s j) := ∫ y, S.cutoff
      (regularEnergyProbePower S.probe (DS.translate y (signedFreeNativeEnergyRep w))) ∂μ
  have he : physicalTraceNativeNormalizer S =ᶠ[𝓝 z] f := by
    filter_upwards [hOut] with w hOutw
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [regularEnergyProbePower_eq_stage, S.cutoffStep.2.2.2.1 _ (hOutw y hy)]
  obtain ⟨hf, hPrice⟩ := normalizer_restrict_jets S μ B hB
  refine ⟨hf.contDiffAt.congr_of_eventuallyEq he, fun n hn => ?_⟩
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  simpa only [B, μ, Measure.real, Measure.restrict_apply_univ] using hPrice n hn z

/-- Uniform annular exclusion on an energy neighborhood reduces the
normalizer and its jets to the fixed spatial strip, with `dy` volume
and only uncompressed probe read norms. -/
theorem physicalTrace_nativeNormalizer_strip_jets (S : Stage s j) {z : E s j} {R M : ℝ}
    (C : NativeCollarBankCostThrough 2 S M)
    (hOut : ∀ᶠ w in 𝓝 z, ∀ y ∉ closedBall (0 : Space3) R,
      probePower S.probe (DS.translate y (signedFreeNativeEnergyRep w)) ≤ S.edge) :
    ContDiffAt ℝ 2 (physicalTraceNativeNormalizer S) z ∧
      ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (physicalTraceNativeNormalizer S) z‖ ≤
        volume.real (closedBall (0 : Space3) R) *
          ((if n = 0 then 1 else C.aperture) * nativeCollarProbePrice S ^ n) := by
  exact normalizer_compact_jets S C (isCompact_closedBall _ _) hOut

private theorem nativeNormalizer_superlevel (S : Stage s j) (z : E s j) :
    let A (y : Space3) := probePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))
    let K := {y | S.edge / 2 ≤ A y}
    IsCompact K ∧
      (∀ᶠ w in 𝓝 z, ∀ y ∉ K,
        probePower S.probe (DS.translate y (signedFreeNativeEnergyRep w)) ≤ S.edge) := by
  intro A K
  obtain ⟨hCont, hDecay⟩ := stage_probePower_continuous_tendsto S (signedFreeNativeEnergyRep_valid z)
  have hTail : ∀ᶠ y in cocompact Space3, A y < S.edge / 2 :=
    hDecay.eventually (Iio_mem_nhds (half_pos S.edgePositive))
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hTail (0 : Space3)
  have hK : IsClosed K := isClosed_le continuous_const hCont
  refine ⟨(isCompact_closedBall (0 : Space3) R).of_isClosed_subset hK ?_, ?_⟩
  · intro y hy
    by_contra hy'
    exact not_lt_of_ge (show S.edge / 2 ≤ A y from hy) (hR hy')
  · obtain ⟨ρ, hρ, _, hUniform⟩ := nativeAnnular_uniform_lt S z
    filter_upwards [ball_mem_nhds z hρ] with w hw y hy
    have hy' : A y ≤ S.edge / 2 := (lt_of_not_ge hy).le
    have h := hUniform w hw (physicalTrace_translateNativeEnergy (s.band j) y)
      ((physicalTrace_translateNativeEnergy_norm _ y).trans (by norm_num))
      ((physicalTrace_nativeAnnularPower_upper S y z).trans_le
        (hy'.trans (by linarith [S.edgePositive])))
    exact ((physicalTrace_nativeAnnularPower_upper S y w).symm.trans_lt h).le

private theorem nativeNormalizer_probe_integral (S : Stage s j) (z : E s j) :
    let A (y : Space3) := probePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))
    Integrable A ∧ (∫ y, A y) ≤
      (2 * Real.pi) ^ 3 * (registeredTraceProbePrice S ^ 3 * ‖z‖ ^ 2) := by
  intro A
  let v := signedFreeNativeEnergyRep z
  let K := registeredTraceProbePrice S
  have hv := signedFreeNativeEnergyRep_valid z
  have hve := signedFreeNativeEnergyRep_energy_valid z
  have he : Amplitude (toEnergy units (scalar v)) := by
    rw [fitRep_scalar_energy_eq]
    exact amplitude_scalar_part hve
  have hE : normAmp (toEnergy units (scalar v)) ≤ ‖z‖ := by
    rw [fitRep_scalar_energy_eq, ← signedFreeNativeEnergyRep_norm z]
    exact normAmp_scalar_part_le hve
  obtain ⟨hA, hMass⟩ := stage_probePower_translation_integral S hv
  refine ⟨hA, ?_⟩
  rw [hMass]
  have hK := registeredTraceProbePrice_nonneg S
  have hCost (i : Fin S.count) :
      (∫ k, ‖S.probe i k sc‖ ^ 2 * ‖v k sc‖ ^ 2) ≤ K ^ 2 * ‖z‖ ^ 2 := by
    have hp := registeredTrace_annularPrice_spec (S.probes i).1
    have hP := (registeredTraceProbePrice_bound S).2 i |>.2.2
    exact (probe_product_integral_le_energy (S.probes i).1 hv he hp.2).trans
      (mul_le_mul (pow_le_pow_left₀ hp.1 hP 2)
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2) (sq_nonneg _) (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ : Fin S.count, K ^ 2 * ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => hCost i
    _ = (S.count : ℝ) * (K ^ 2 * ‖z‖ ^ 2) := by simp
    _ ≤ K ^ 3 * ‖z‖ ^ 2 := by
      calc
        _ ≤ K * (K ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (registeredTraceProbePrice_bound S).1 (by positivity)
        _ = _ := by ring

/-- On every upper-band energy ball the original aperture has a uniform
jet envelope. The spatial superlevel set moves with the label. Its
Lebesgue volume is bounded by the total Plancherel power and the edge. -/
theorem physicalTrace_nativeNormalizer_ball_jets (S : Stage s j) {M U : ℝ}
    (C : NativeCollarBankCostThrough 2 S M) (n : ℕ) (hn : n ≤ 2)
    (z : E s j) (hz : ‖z‖ ≤ U) :
    ‖iteratedFDeriv ℝ n (physicalTraceNativeNormalizer S) z‖ ≤
      ((2 * Real.pi) ^ 3 * (registeredTraceProbePrice S ^ 3 * U ^ 2) / (S.edge / 2)) *
        ((if n = 0 then 1 else C.aperture) * nativeCollarProbePrice S ^ n) := by
  let A (y : Space3) := probePower S.probe (DS.translate y (signedFreeNativeEnergyRep z))
  let K := {y | S.edge / 2 ≤ A y}
  obtain ⟨hK, hOut⟩ := nativeNormalizer_superlevel S z
  obtain ⟨hInt, hMass⟩ := nativeNormalizer_probe_integral S z
  have hVol : volume.real K ≤
      (2 * Real.pi) ^ 3 * (registeredTraceProbePrice S ^ 3 * U ^ 2) / (S.edge / 2) := by
    apply (le_div_iff₀ (half_pos S.edgePositive)).mpr
    rw [mul_comm]
    refine (mul_meas_ge_le_integral_of_nonneg (f := A)
      (.of_forall fun y => Finset.sum_nonneg fun i _ => sq_nonneg _) hInt _).trans ?_
    exact hMass.trans (by
      gcongr
      exact pow_nonneg (registeredTraceProbePrice_nonneg S) _)
  have hPrice := (normalizer_compact_jets S C hK hOut).2 n hn
  exact hPrice.trans (mul_le_mul_of_nonneg_right hVol
    (mul_nonneg (by split <;> first | exact zero_le_one | exact C.apertureNonneg)
      (pow_nonneg (nativeCollarProbePrice_nonneg S) _)))

/-- Without a uniform price, the same original aperture is globally C².
For each base label its translates decay by Riemann–Lebesgue, and the
fixed probe norms provide a common exterior neighborhood. -/
theorem physicalTrace_nativeNormalizer_contDiff (S : Stage s j) :
    ContDiff ℝ 2 (physicalTraceNativeNormalizer S) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨hK, hOut⟩ := nativeNormalizer_superlevel S z
  exact (normalizer_compact_jets S (nativeCollarBankCostThrough 2 S 1) hK hOut).1

end QG.Scalar.Fields
