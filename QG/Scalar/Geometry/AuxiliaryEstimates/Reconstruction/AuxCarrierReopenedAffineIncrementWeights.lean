import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleClosedLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEntrancePrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierLocalizedUncut

/-! Recover the increment weights from the time rate of the same uncut orbit. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderCutRescaledWeight rescaledCutWeight rescaledCutWeight_eLpNorm_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWaveBudget
open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxHeartbeats 3000000 in
/-- Integrating the actual time rate on the signed interval gives the
same weighted L² order for the increment, with no norm on the entrance. -/
theorem CarrierUncutEvolution.increment_weight_of_time_rate
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ t : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    (U : CarrierUncutEvolution c P M Q ρ a v₀) (hρ : 0 < ρ)
    (ht : t ∈ Ioo (-ρ) ρ) (j : ReducedComponent) (m : ℕ) {B : ℝ≥0∞} (hB : B < ∞)
    (hRate : ∀ τ ∈ uIcc 0 t,
      eLpNorm (cylinderWeightedMode m (fun l ξ => U.state τ (.inr (0,j)) (l,ξ)))
        2 phaseFrequencyMeasure ≤ B) :
    eLpNorm (cylinderWeightedMode m (fun l ξ => U.state t (.inl j) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal (|t| * B.toReal) := by
  have hSub : uIcc 0 t ⊆ Ioo (-ρ) ρ := ordConnected_Ioo.uIcc_subset ⟨by linarith,hρ⟩ ht
  rw [← carrierRescaledNorm_one_eq_weighted]
  apply cylinderRescaledNorm_le_of_tendsto 1 m (tendsto_cylinderCut (U.state t (.inl j)))
  refine Eventually.of_forall fun n => ?_
  let W := (cylinderCutRescaledWeight 1 m n).restrictScalars ℝ
  have he (v : CylinderL2) :
      ‖W v‖ₑ = carrierRescaledNorm 1 m (fun l ξ => cylinderCut n v (l,ξ)) := by
    change ‖cylinderCutRescaledWeight 1 m n v‖ₑ = _
    rw [enorm_cylinderCutRescaledWeight]
    apply eLpNorm_congr_ae
    filter_upwards [cylinderCut_ae n v] with p hp
    by_cases h : p ∈ cylinderCutSet n
    · simp only [hp,rescaledCutWeight,cylinderRescaledMode,indicator_of_mem h]
    · simp only [hp,rescaledCutWeight,cylinderRescaledMode,indicator_of_notMem h,zero_mul,mul_zero]
  let f (τ : ℝ) := W (U.state τ (.inr (0,j)))
  have hf : ContinuousOn f (uIcc 0 t) := W.continuous.comp_continuousOn
    (fun τ hτ => ((hasDerivAt_pi.mp (U.time τ (hSub hτ))) (.inr (0,j))).continuousAt.continuousWithinAt)
  have hD (τ : ℝ) (hτ : τ ∈ uIcc 0 t) :
      HasDerivAt (fun σ => W (U.state σ (.inl j))) (f τ) τ :=
    W.hasFDerivAt.comp_hasDerivAt τ (U.hasDerivAt_configuration (hSub hτ) j)
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hf.intervalIntegrable
  rw [U.entrance,Sum.elim_inl,map_zero,sub_zero] at hInt
  have hBound (τ : ℝ) (hτ : τ ∈ uIcc 0 t) : ‖f τ‖ ≤ B.toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hB.ne,ofReal_norm,he]
    exact (carrierRescaledNorm_cut_le 1 m n _).trans <|
      (carrierRescaledNorm_one_eq_weighted m _).le.trans (hRate τ hτ)
  change carrierRescaledNorm 1 m (fun l ξ => cylinderCut n (U.state t (.inl j)) (l,ξ)) ≤ _
  rw [← he, ← ofReal_norm, ← hInt]
  apply ENNReal.ofReal_le_ofReal
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hm : volume (uIoc 0 t) ≠ ∞ := by
    rw [uIoc,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hmono : (∫ τ in uIoc 0 t, ‖f τ‖) ≤ ∫ τ in uIoc 0 t, B.toReal := setIntegral_mono_on
    ((hf.norm.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    (integrableOn_const hm) measurableSet_uIoc
    (fun τ hτ => hBound τ (uIoc_subset_uIcc hτ))
  refine hmono.trans_eq ?_
  rw [setIntegral_const,Measure.real,uIoc,Real.volume_Ioc,ENNReal.toReal_ofReal]
  · rw [smul_eq_mul, max_sub_min_eq_abs, sub_zero]
  · exact sub_nonneg.mpr (min_le_max)

end QG.Scalar.Geometry.AuxiliaryPrice
