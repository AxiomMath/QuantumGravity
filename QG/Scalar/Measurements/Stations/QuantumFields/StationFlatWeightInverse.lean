import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatWeight
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore
import QG.Scalar.Measurements.Area.Exterior.Fourier

/-! Inverse-square-root energy weight on the finite smooth flat core. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore
open private stationFlat_support_Icc from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatPoincare
open private lowerAll_preserves_support from QG.Scalar.Measurements.Area.Traces.ModeRadial
open private transform1_half_plancherel from QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy

set_option autoImplicit false

private theorem stationFlatWeight_inverseRadial
    (c : Constants) {f : ℝ → ℝ} (hf : GramData f) (hf₂ : MemLp f 2 volume) :
    let D (p : ℝ) := (Real.sqrt (c.hbar * p))⁻¹ ^ 2 * (8 * p / c.hbar) *
      ‖transform1 f (2 * p)‖ ^ 2
    IntegrableOn D (Ioi 0) ∧
      (∫ p in Ioi (0 : ℝ), D p) = (2 / c.hbar ^ 2) * ∫ r : ℝ, (f r) ^ 2 := by
  intro D
  let G (ξ : ℝ) := ‖transform1 f ξ‖ ^ 2
  have hG : Integrable G := (Area.Exterior.transform1_normSq hf.integrable hf₂).1
  have hScale := (integrableOn_Ioi_comp_mul_left_iff G 0
    (by norm_num : 0 < (2 : ℝ))).2
    (by simpa only [mul_zero] using (hG.integrableOn : IntegrableOn G (Ioi 0)))
  have hEq : D =ᵐ[volume.restrict (Ioi 0)] fun p => (8 / c.hbar ^ 2) * G (2 * p) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with p hp
    have hp' : 0 < p := mem_Ioi.mp hp
    change (Real.sqrt (c.hbar * p))⁻¹ ^ 2 * (8 * p / c.hbar) * G (2 * p) = _
    rw [inv_pow, Real.sq_sqrt (mul_nonneg c.quantum.le hp'.le)]
    field_simp [c.quantum.ne', hp'.ne']
  refine ⟨(hScale.const_mul (8 / c.hbar ^ 2)).congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq, integral_const_mul,
    integral_comp_mul_left_Ioi G 0 (by norm_num : 0 < (2 : ℝ)),
    mul_zero, smul_eq_mul, transform1_half_plancherel hf.integrable hf₂]
  ring

/-- The inverse square root of the energy weight is defined on the smooth
flat core, with squared operator bound `8 B / ℏ` in the amplitude norm. -/
theorem stationFlatSum_inverseSqrt
    (c : Constants) (I : Band) (s : Finset ModeIndex)
    {B : ℝ} {F : Profile} (hB : 0 < B) (hF : smoothList F (Ioo 0 B))
    (_hs : Function.support F ⊆ ↑s) :
    let u := stationFlatSum c I s F
    let v := weightAmp (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹) u
    Amplitude v ∧ normAmp v ^ 2 ≤ (8 * B / c.hbar) * normAmp u ^ 2 := by
  intro u v
  have hData (j : ModeIndex) := flatCore_data hF j
  have hGram (j : ModeIndex) (_ : j ∈ s) : GramData (F j) :=
    gramData_of_smooth_compact (hData j).1 (hData j).2.1
  have hZero (j : ModeIndex) (r : ℝ) (hr : r ≤ 0) : F j r = 0 :=
    Function.notMem_support.mp fun h => (not_lt_of_ge hr) ((hData j).2.2 (subset_closure h)).1
  have hAbove (j : ModeIndex) (r : ℝ) (hr : r > B) : F j r = 0 :=
    Function.notMem_support.mp fun h => (not_lt_of_ge hr.le) ((hData j).2.2 (subset_closure h)).2
  have hLower (j : ModeIndex) (hj : j ∈ s) : MemLp (lowerAll j.degree (F j)) 2 volume := by
    obtain ⟨h₀, h₁⟩ := lowerAll_preserves_support j.degree hB.le (hZero j) (hAbove j)
    exact ((hGram j hj).lowerAll j.degree).continuous.memLp_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (stationFlat_support_Icc h₀ h₁))
  let W (p : ℝ) := (Real.sqrt (c.hbar * p))⁻¹
  have hW : Measurable W := by fun_prop
  have hRadial (j : ModeIndex) (hj : j ∈ s) :=
    stationFlatWeight_inverseRadial c ((hGram j hj).lowerAll j.degree) (hLower j hj)
  obtain ⟨hAmp, hNorm⟩ :=
    stationFlatSum_multiplier c I s W hW hGram (fun j hj => (hRadial j hj).1)
  refine ⟨hAmp, ?_⟩
  change normAmp (weightAmp (fun k => W ‖k‖) (stationFlatSum c I s F)) ^ 2 ≤ _
  change _ ≤ (8 * B / c.hbar) * normAmp (stationFlatSum c I s F) ^ 2
  rw [hNorm, stationFlatSum_norm c I s (fun j _ => (hData j).1) (fun j _ => (hData j).2.1),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hPoincare := (stationFlat_lowerAll_poincare j.degree (hGram j hj) hB
    (hZero j) (hAbove j)).1
  rw [(hRadial j hj).2]
  calc
    _ = (2 / c.hbar) * ∫ r : ℝ, (lowerAll j.degree (F j) r) ^ 2 := by
      field_simp [c.quantum.ne']
    _ ≤ (2 / c.hbar) * (8 * B * (radialGram (F j) (F j)).re) :=
      mul_le_mul_of_nonneg_left hPoincare (by positivity [c.quantum])
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
