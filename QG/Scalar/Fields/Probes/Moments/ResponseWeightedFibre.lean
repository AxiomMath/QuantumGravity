import QG.Scalar.Fields.Probes.Moments.ResponseWeightedSymbol
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The momentum-fibre integral for the order `23 / 15` quadratic cost. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields
open QG.Boson ScalarModel

/-- The square majorant on the fibre with contracted momentum `-z`. -/
def responseFibre (z u : Space3) : ℝ :=
  ‖u‖ ^ (-23 / 15 : ℝ) * ‖z - u‖ ^ (-23 / 15 : ℝ) /
    min ‖u‖ (min ‖z - u‖ ‖z‖)

@[fun_prop] theorem measurable_responseFibre :
    Measurable (fun p : Space3 × Space3 => responseFibre p.1 p.2) := by
  unfold responseFibre
  fun_prop

theorem responseFibre_nonneg (z u : Space3) : 0 ≤ responseFibre z u := by
  unfold responseFibre
  positivity

private def responsePole (u : Space3) : ℝ :=
  (Metric.ball (0 : Space3) (1 / 2)).indicator (fun v : Space3 => ‖v‖ ^ (-38 / 15 : ℝ)) u

private theorem responsePole_integrable : Integrable responsePole volume := by
  have hmeas : Measurable (fun v : Space3 => ‖v‖ ^ (-38 / 15 : ℝ)) := by fun_prop
  refine (integrableOn_ball_of_norm_le_rpow (C := 1) (α := 38 / 15)
    (by simp) (by norm_num) ?_ hmeas.aestronglyMeasurable).integrable_indicator measurableSet_ball
  exact ae_of_all _ fun v => by rw [Real.norm_of_nonneg (by positivity), one_mul, neg_div]

private theorem responsePole_nonneg (u : Space3) : 0 ≤ responsePole u := by
  unfold responsePole
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

private def responseTail (u : Space3) : ℝ := (1 + ‖u‖) ^ (-46 / 15 : ℝ)

private theorem responseTail_integrable : Integrable responseTail volume := by
  unfold responseTail
  rw [neg_div]
  exact integrable_one_add_norm (E := Space3) (μ := volume) (r := (46 / 15 : ℝ)) (by norm_num)

private theorem responseFibre_comm (z u : Space3) :
    responseFibre z (z - u) = responseFibre z u := by
  simp only [responseFibre, sub_sub_cancel]
  rw [mul_comm, min_left_comm]

private theorem responseFibre_near {z u : Space3} (hz : ‖z‖ = 1) (hu : ‖u‖ < 1 / 2) :
    responseFibre z u ≤ (1 / 2 : ℝ) ^ (-23 / 15 : ℝ) * responsePole u := by
  have hb : 1 / 2 ≤ ‖z - u‖ := by
    have h := norm_add_le (z - u) u
    rw [sub_add_cancel, hz] at h
    linarith
  have hp : u ∈ Metric.ball 0 (1 / 2) := mem_ball_zero_iff.mpr hu
  rw [responseFibre, hz, min_eq_left (le_min (hu.le.trans hb) (by linarith)),
    responsePole, Set.indicator_of_mem hp]
  by_cases hzero : u = 0
  · simp [hzero]
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hzero
  rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_neg_one, ← Real.rpow_add ha,
    show (-23 / 15 : ℝ) + -1 = -38 / 15 by norm_num, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by norm_num))
    (Real.rpow_nonneg (norm_nonneg _) _)

private theorem responseFibre_far {z u : Space3} (hz : ‖z‖ = 1)
    (ha : 1 / 2 ≤ ‖u‖) (hb : 1 / 2 ≤ ‖z - u‖) :
    responseFibre z u ≤
      (2 * (1 / 3 : ℝ) ^ (-23 / 15 : ℝ) * (1 / 5 : ℝ) ^ (-23 / 15 : ℝ)) * responseTail u := by
  let r := (1 + ‖u‖)
  have hr : 0 < r := by dsimp [r]; positivity
  have ha' : 1 / 3 * r ≤ ‖u‖ := by dsimp [r]; linarith
  have hb' : 1 / 5 * r ≤ ‖z - u‖ := by
    have h := norm_sub_le z (z - u)
    rw [sub_sub_cancel, hz] at h
    dsimp [r]
    linarith
  have ma := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 3 : ℝ) * r) ha'
    (by norm_num : (-23 / 15 : ℝ) ≤ 0)
  have mb := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 5 : ℝ) * r) hb'
    (by norm_num : (-23 / 15 : ℝ) ≤ 0)
  rw [Real.mul_rpow (by norm_num) hr.le] at ma mb
  rw [responseFibre, hz]
  calc
    _ ≤ (‖u‖ ^ (-23 / 15 : ℝ) * ‖z - u‖ ^ (-23 / 15 : ℝ)) / (1 / 2) := by
      gcongr
      exact le_min ha (le_min hb (by norm_num))
    _ ≤ (((1 / 3 : ℝ) ^ (-23 / 15 : ℝ) * r ^ (-23 / 15 : ℝ)) *
         ((1 / 5 : ℝ) ^ (-23 / 15 : ℝ) * r ^ (-23 / 15 : ℝ))) / (1 / 2) := by gcongr
    _ = _ := by
      change _ = _ * r ^ (-46 / 15 : ℝ)
      rw [show (-46 / 15 : ℝ) = -23 / 15 + -23 / 15 by norm_num, Real.rpow_add hr]
      ring

private def responseUnitA : ℝ := (1 / 2 : ℝ) ^ (-23 / 15 : ℝ)
private def responseUnitB : ℝ := 2 * (1 / 3 : ℝ) ^ (-23 / 15 : ℝ) * (1 / 5 : ℝ) ^ (-23 / 15 : ℝ)

private theorem responseUnitA_nonneg : 0 ≤ responseUnitA := by unfold responseUnitA; positivity
private theorem responseUnitB_nonneg : 0 ≤ responseUnitB := by unfold responseUnitB; positivity

private def responseUnitMajorant (z u : Space3) : ℝ :=
  responseUnitA * responsePole u + responseUnitA * responsePole (z - u) + responseUnitB * responseTail u

private theorem responseUnitMajorant_dom (z u : Space3) (hz : ‖z‖ = 1) :
    responseFibre z u ≤ responseUnitMajorant z u := by
  have h₀ := mul_nonneg responseUnitA_nonneg (responsePole_nonneg u)
  have h₁ := mul_nonneg responseUnitA_nonneg (responsePole_nonneg (z - u))
  have ht : 0 ≤ responseTail u := by unfold responseTail; positivity
  have h₂ := mul_nonneg responseUnitB_nonneg ht
  unfold responseUnitMajorant
  by_cases hnear : ‖u‖ < 1 / 2
  · exact (responseFibre_near hz hnear).trans ((le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂))
  by_cases hnear' : ‖z - u‖ < 1 / 2
  · rw [← responseFibre_comm z u]
    exact (responseFibre_near hz hnear').trans ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
  · exact (responseFibre_far hz (le_of_not_gt hnear) (le_of_not_gt hnear')).trans
      (le_add_of_nonneg_left (add_nonneg h₀ h₁))

private theorem responseUnitMajorant_integrable (z : Space3) :
    Integrable (responseUnitMajorant z) volume := by
  have hs : Integrable (fun u => responsePole (z - u)) volume :=
    ((volume : Measure Space3).measurePreserving_sub_left z).integrable_comp_of_integrable responsePole_integrable
  exact ((responsePole_integrable.const_mul responseUnitA).add (hs.const_mul responseUnitA)).add
    (responseTail_integrable.const_mul responseUnitB)

private theorem responseUnitMajorant_integral (z : Space3) :
    (∫ u, responseUnitMajorant z u) =
      2 * (responseUnitA * ∫ u, responsePole u) + responseUnitB * (∫ u, responseTail u) := by
  have hs : Integrable (fun u => responsePole (z - u)) volume :=
    ((volume : Measure Space3).measurePreserving_sub_left z).integrable_comp_of_integrable responsePole_integrable
  have h₀ := responsePole_integrable.const_mul responseUnitA
  have h₁ := hs.const_mul responseUnitA
  have h₂ := responseTail_integrable.const_mul responseUnitB
  have h01 : Integrable (fun u => responseUnitA * responsePole u + responseUnitA * responsePole (z - u)) volume :=
    h₀.add h₁
  unfold responseUnitMajorant
  rw [integral_add h01 h₂, integral_add h₀ h₁]
  simp only [integral_const_mul, integral_sub_left_eq_self]
  ring

private theorem responseFibre_unit : ∃ D : ℝ, 0 < D ∧ ∀ z : Space3, ‖z‖ = 1 →
    Integrable (responseFibre z) volume ∧ (∫ u, responseFibre z u) ≤ D := by
  let D := 2 * (responseUnitA * ∫ u, responsePole u) + responseUnitB * (∫ u, responseTail u)
  have hp : 0 ≤ ∫ u, responsePole u := integral_nonneg responsePole_nonneg
  have ht : 0 ≤ ∫ u, responseTail u := integral_nonneg fun u => by unfold responseTail; positivity
  have hD : 0 ≤ D := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg responseUnitA_nonneg hp))
    (mul_nonneg responseUnitB_nonneg ht)
  refine ⟨D + 1, add_pos_of_nonneg_of_pos hD zero_lt_one, fun z hz => ?_⟩
  have hm : Measurable (responseFibre z) := by
    unfold responseFibre
    fun_prop
  have hM := responseUnitMajorant_integrable z
  have hi : Integrable (responseFibre z) volume := hM.mono' hm.aestronglyMeasurable <| ae_of_all _ fun u => by
    rw [Real.norm_of_nonneg (responseFibre_nonneg z u)]
    exact responseUnitMajorant_dom z u hz
  have hb := integral_mono hi hM (fun u => responseUnitMajorant_dom z u hz)
  rw [responseUnitMajorant_integral] at hb
  exact ⟨hi, hb.trans (le_add_of_nonneg_right zero_le_one)⟩

private theorem responseFibre_smul {r : ℝ} (hr : 0 < r) (z u : Space3) :
    responseFibre (r • z) (r • u) = r ^ (-61 / 15 : ℝ) * responseFibre z u := by
  simp only [responseFibre, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), ← mul_min_of_nonneg _ _ hr.le]
  rw [show (-61 / 15 : ℝ) = -23 / 15 + -23 / 15 + -1 by norm_num,
    Real.rpow_add hr, Real.rpow_add hr, Real.rpow_neg_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The fibre integral with the two squared removal weights and Lebesgue
    measure in dimension three. The constant is independent of the total
    momentum, including its direction. -/
theorem response_weighted_fibre : ∃ D : ℝ, 0 < D ∧ ∀ z : Space3,
    Integrable (responseFibre z) volume ∧
      (∫ u, responseFibre z u) ≤ D * ‖z‖ ^ (-16 / 15 : ℝ) := by
  obtain ⟨D, hD, hunit⟩ := responseFibre_unit
  refine ⟨D, hD, fun z => ?_⟩
  by_cases hz : z = 0
  · subst z
    have e : responseFibre (0 : Space3) = 0 := by
      funext u
      unfold responseFibre
      rw [norm_zero, min_eq_right (norm_nonneg _), min_eq_right (norm_nonneg _), div_zero]
      rfl
    rw [e]
    exact ⟨integrable_zero _ _ _, by simp⟩
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let w : Space3 := r⁻¹ • z
  have hw : ‖w‖ = 1 := by
    rw [show w = r⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hr.ne'
  have hwz : r • w = z := by simp only [w, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  obtain ⟨hi, hb⟩ := hunit w hw
  have hscale : responseFibre z =
      fun u => r ^ (-61 / 15 : ℝ) * responseFibre w (r⁻¹ • u) := by
    funext u
    have h := responseFibre_smul hr w (r⁻¹ • u)
    simpa only [hwz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h
  have hi' : Integrable (responseFibre z) volume :=
    hscale.symm ▸ (hi.comp_smul (inv_ne_zero hr.ne')).const_mul (r ^ (-61 / 15 : ℝ))
  refine ⟨hi', ?_⟩
  rw [show responseFibre z = _ from hscale, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]
  norm_num
  change r ^ (-(16 / 15) : ℝ) * (∫ u, responseFibre w u) ≤ D * r ^ (-(16 / 15) : ℝ)
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end QG.Scalar.Fields
