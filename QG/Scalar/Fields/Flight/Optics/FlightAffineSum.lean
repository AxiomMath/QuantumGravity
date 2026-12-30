import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

/-! The sum of the affine reads is represented by one vector in the affine L² space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private summable_inverse_degree_four from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
open private faceAffineInner faceAffineIntegral from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option maxHeartbeats 1200000

attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

theorem flight_affine_sum {B C : ℝ} (hB : 0 < B) {Z : ModeIndex → ℝ → ℝ}
    (hc : ∀ j, ContinuousOn (Z j) (Icc 0 B))
    (hZ : ∀ j s, s ∈ Icc 0 B → |Z j s| ≤ C / ((j.degree:ℝ)+1)^9) :
    ∃ v : FaceAffineL2 B, ∀ {F : Profile} (hF : energyDomain true B F),
      HasSum (fun j => ∫ s in (0:ℝ)..B, F j s * Z j s) ⟪facePosition hB hF,v⟫_ℝ := by
  let T : Profile := fun j => (Ioo 0 B).indicator (Z j)
  let d (j : ModeIndex) : ℝ := (j.degree : ℝ) + 1
  have hd (j : ModeIndex) : 1 ≤ d j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let majorant (j : ModeIndex) : ℝ := C^2 * (d j ^ 4)⁻¹
  have hSummable : Summable majorant := summable_inverse_degree_four.mul_left (C^2)
  have hMeas : Measurable (faceMasterProfile T) := by
    apply measurable_from_prod_countable_right
    intro j
    change Measurable ((Ioo 0 B).indicator (Z j))
    rw [← piecewise_eq_indicator]
    exact ((hc j).mono Ioo_subset_Icc_self).measurable_piecewise continuousOn_const measurableSet_Ioo
  have hSquare : (∑' j, ∫⁻ s, ENNReal.ofReal (T j s ^ 2)) < ⊤ := by
    apply faceRadialSum_lt_top (K := Icc 0 B) (A := majorant) isCompact_Icc
      (fun j => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hd j)) _)))
      hSummable
    · intro j s
      by_cases hs : s ∈ Ioo 0 B
      · rw [show T j s = Z j s from indicator_of_mem hs _]
        have hp : 0 < d j := zero_lt_one.trans_le (hd j)
        calc
          (Z j s)^2 ≤ (C / d j ^ 9)^2 := by
            simpa only [sq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) (hZ j s (Ioo_subset_Icc_self hs)) 2
          _ ≤ majorant j := by
            change (C / d j ^ 9)^2 ≤ C^2 * (d j ^ 4)⁻¹
            rw [div_pow, ← pow_mul, ← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left (sq_nonneg C) (pow_pos hp _)
              (pow_le_pow_right₀ (hd j) (by decide))
      · rw [show T j s = 0 from indicator_of_notMem hs _, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hd j)) _))
    · intro j s hs
      have ho : s ∉ Ioo 0 B := fun ho => hs (Ioo_subset_Icc_self ho)
      simp only [T, indicator_of_notMem ho, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hT : MemLp (faceMasterProfile T) 2 (faceAffineMeasure B) := by
    apply faceSquare_memLp hMeas
    rw [faceAffineMeasure, lintegral_prod _ (hMeas.pow_const 2).ennreal_ofReal.aemeasurable,
      lintegral_count]
    exact (ENNReal.tsum_le_tsum fun _ => setLIntegral_le_lintegral _ _).trans_lt hSquare
  let v : FaceAffineL2 B := hT.toLp (faceMasterProfile T)
  refine ⟨v, ?_⟩
  intro F hF
  have hAE := faceAffineInner (facePosition_memLp hB hF) hT
  have hInt : Integrable (fun p : ModeIndex × ℝ => F p.1 p.2 * T p.1 p.2) (faceAffineMeasure B) :=
    (L2.integrable_inner (𝕜 := ℝ) (facePosition hB hF) v).congr hAE
  have hRadial (j : ModeIndex) :
      (∫ s in Ioo 0 B, F j s * T j s) = ∫ s in (0:ℝ)..B, F j s * Z j s := by
    rw [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun s hs => by
      change F j s * T j s = F j s * Z j s
      rw [show T j s = Z j s from indicator_of_mem hs _]
  have hSum : Summable (fun j => ∫ s in (0:ℝ)..B, F j s * Z j s) := by
    simpa only [hRadial] using (integrable_count_iff.mp hInt.integral_prod_left).of_norm
  have hInner : ⟪facePosition hB hF,v⟫_ℝ = ∑' j, ∫ s in (0:ℝ)..B, F j s * Z j s := by
    change ⟪(facePosition_memLp hB hF).toLp _, hT.toLp _⟫_ℝ = _
    rw [L2.inner_def, integral_congr_ae hAE, faceAffineIntegral hInt]
    exact tsum_congr hRadial
  rw [hInner]
  exact hSum.hasSum

end QG.Scalar.Fields
