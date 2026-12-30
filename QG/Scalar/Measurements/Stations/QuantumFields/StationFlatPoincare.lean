import QG.Scalar.Measurements.Area.Exterior.AreaExteriorProfileBudget
import QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy
import QG.Scalar.Measurements.Area.Traces.ModeRadial

/-! Whole-line bounds from the positive-frequency Gram form on a finite ray. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone

open private exteriorRadial_l1_sq from QG.Scalar.Measurements.Area.Exterior.AreaExteriorProfileBudget
open private transform1_half_plancherel from QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial

set_option autoImplicit false

private theorem stationFlat_support_Icc {f : ℝ → ℝ} {B : ℝ}
    (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    tsupport f ⊆ Icc 0 B := by
  apply closure_minimal _ isClosed_Icc
  intro r hr
  exact ⟨le_of_not_gt (fun h => hr (h₀ r h.le)), le_of_not_gt (fun h => hr (hB r h))⟩

/-- Cauchy–Schwarz on the support interval gives the exact length factor. -/
theorem stationFlat_integral_norm_sq_le {f : ℝ → ℝ} {B : ℝ}
    (hf : GramData f) (hBpos : 0 < B) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, ‖f r‖)^2 ≤ B * (∫ r : ℝ, (f r)^2) := by
  simpa only [Real.norm_eq_abs, Real.volume_real_Icc_of_le hBpos.le, sub_zero] using
    exteriorRadial_l1_sq hf.continuous (stationFlat_support_Icc h₀ hB)

private theorem stationFlat_transform1_norm_le {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    ‖transform1 f ξ‖ ≤ (∫ r : ℝ, ‖f r‖) / Real.sqrt (2 * Real.pi) := by
  rw [transform1_of_integrable hf, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real] using
    norm_integral_le_integral_norm (fun r : ℝ => cis (-ξ*r) * (f r : ℂ))

private theorem stationFlat_radialGram_real {f : ℝ → ℝ} (hf : GramData f) :
    (radialGram f f).re = ∫ ξ in Ioi (0 : ℝ), ξ * ‖transform1 f ξ‖^2 := by
  have hcast := Complex.ofRealCLM.integral_comp_comm hf.weightedIntegrable
  change (∫ ξ in Ioi (0 : ℝ), Complex.ofReal (ξ * ‖transform1 f ξ‖^2)) =
    Complex.ofReal (∫ ξ in Ioi (0 : ℝ), ξ * ‖transform1 f ξ‖^2) at hcast
  have hNorm (ξ : ℝ) :
      conj (transform1 f ξ) * transform1 f ξ = (‖transform1 f ξ‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  unfold radialGram
  simp_rw [hNorm, ← Complex.ofReal_mul]
  rw [hcast, Complex.ofReal_re]

/-- The positive-frequency Gram form controls the full square integral with a
constant proportional to the available support length. -/
theorem stationFlat_radial_poincare {f : ℝ → ℝ} {B : ℝ}
    (hf : GramData f) (hBpos : 0 < B) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, (f r)^2) ≤ 8 * B * (radialGram f f).re := by
  let a := B⁻¹
  let S := ∫ r : ℝ, (f r)^2
  let G (ξ : ℝ) := ‖transform1 f ξ‖^2
  have ha : 0 < a := inv_pos.mpr hBpos
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (stationFlat_support_Icc h₀ hB)
  have hf₂ : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hG : Continuous G := (transform1_of_integrable_continuous hf.integrable).norm.pow 2
  have hLowPoint (ξ : ℝ) : G ξ ≤ B * S / (2 * Real.pi) := by
    have hFourier := pow_le_pow_left₀ (norm_nonneg _)
      (stationFlat_transform1_norm_le hf.integrable ξ) 2
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi)] at hFourier
    exact hFourier.trans (div_le_div_of_nonneg_right
      (stationFlat_integral_norm_sq_le hf hBpos h₀ hB) (by positivity))
  have hLowI : IntegrableOn G (Ioc 0 a) :=
    hG.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hConstI : IntegrableOn (fun _ : ℝ => B*S/(2*Real.pi)) (Ioc 0 a) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hLow : (∫ ξ in Ioc 0 a, G ξ) ≤ S / 4 := by
    calc
      _ ≤ ∫ _ in Ioc 0 a, B * S / (2 * Real.pi) :=
        setIntegral_mono_on hLowI hConstI measurableSet_Ioc (fun ξ _ => hLowPoint ξ)
      _ = S / (2 * Real.pi) := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          Real.volume_real_Ioc_of_le ha.le, sub_zero]
        rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]
      _ ≤ S / 4 := div_le_div_of_nonneg_left hS (by norm_num) (by linarith [Real.pi_gt_three])
  have hWeighted : IntegrableOn (fun ξ => ξ * G ξ) (Ioi 0) := hf.weightedIntegrable
  have hSubset : Ioi a ⊆ Ioi (0 : ℝ) := fun _ hξ => ha.trans (mem_Ioi.mp hξ)
  have hHighPoint (ξ : ℝ) (hξ : ξ ∈ Ioi a) : G ξ ≤ B * (ξ * G ξ) := by
    have hξ' : 1 ≤ B * ξ := by
      have h := mul_le_mul_of_nonneg_left (mem_Ioi.mp hξ).le hBpos.le
      simpa only [a, mul_inv_cancel₀ hBpos.ne'] using h
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hξ'
  have hHighBI : IntegrableOn (fun ξ => B * (ξ * G ξ)) (Ioi a) := by
    have h : IntegrableOn (fun ξ => B * (ξ * G ξ)) (Ioi 0) := hWeighted.const_mul B
    exact h.mono_set hSubset
  have hHighI : IntegrableOn G (Ioi a) := by
    apply hHighBI.mono' hG.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hHighPoint ξ hξ
  have hGram : (radialGram f f).re = ∫ ξ in Ioi (0 : ℝ), ξ * G ξ :=
    stationFlat_radialGram_real hf
  have hWeightedNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun ξ => ξ * G ξ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with ξ hξ
    exact mul_nonneg (mem_Ioi.mp hξ).le (sq_nonneg _)
  have hHigh : (∫ ξ in Ioi a, G ξ) ≤ B * (radialGram f f).re := by
    calc
      _ ≤ ∫ ξ in Ioi a, B * (ξ * G ξ) :=
        setIntegral_mono_on hHighI hHighBI measurableSet_Ioi hHighPoint
      _ = B * ∫ ξ in Ioi a, ξ * G ξ := by rw [integral_const_mul]
      _ ≤ B * (radialGram f f).re := by
        rw [hGram]
        exact mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hWeighted hWeightedNonneg (ae_of_all _ hSubset)) hBpos.le
  have hSplit : S / 2 = (∫ ξ in Ioc 0 a, G ξ) + (∫ ξ in Ioi a, G ξ) := by
    rw [← transform1_half_plancherel hf.integrable hf₂, ← Ioc_union_Ioi_eq_Ioi ha.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hLowI hHighI]
  have hGramNonneg : 0 ≤ (radialGram f f).re := by
    rw [hGram]
    exact integral_nonneg_of_ae hWeightedNonneg
  change S ≤ 8 * B * (radialGram f f).re
  rw [mul_assoc]
  linarith only [hSplit, hLow, hHigh, mul_nonneg hBpos.le hGramNonneg]

/-- Backward radial lowering preserves the support and the Gram cost used in
the two bounds, uniformly in the angular degree. -/
theorem stationFlat_lowerAll_poincare (l : ℕ) {f : ℝ → ℝ} {B : ℝ}
    (hf : GramData f) (hBpos : 0 < B) (h₀ : ∀ r ≤ 0, f r = 0) (hB : ∀ r > B, f r = 0) :
    (∫ r : ℝ, (lowerAll l f r)^2) ≤ 8 * B * (radialGram f f).re ∧
      (∫ r : ℝ, ‖lowerAll l f r‖)^2 ≤ B * (∫ r : ℝ, (lowerAll l f r)^2) := by
  obtain ⟨hl₀, hlB⟩ := lowerAll_preserves_support l hBpos.le h₀ hB
  refine ⟨?_, stationFlat_integral_norm_sq_le (hf.lowerAll l) hBpos hl₀ hlB⟩
  rw [← lowerAll_radialGram l hf hf]
  exact stationFlat_radial_poincare (hf.lowerAll l) hBpos hl₀ hlB

end QG.Scalar.Measurements.Stations
