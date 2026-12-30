import QG.ScalarModel.Observables
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Positive

/-! The writer resolvent and contractive approximation in the original star subalgebra. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {H K : Hilbert}

private def stationWriterInvSymbol (t : ℝ) : ℝ := (1 + max 0 t)⁻¹

private theorem stationWriterInvSymbol_continuous : Continuous stationWriterInvSymbol :=
  (continuous_const.add (continuous_const.max continuous_id)).inv₀ fun t =>
    (add_pos_of_pos_of_nonneg zero_lt_one (le_max_left (0 : ℝ) t)).ne'

/-- The bounded inverse of the identity plus the adjoint square of the column. -/
def stationWriterInv (A : Between H K) : Op H :=
  cfc stationWriterInvSymbol (A.adjoint.comp A)

private theorem stationWriterInv_identities (A : Between H K) :
    (1 + A.adjoint.comp A) * stationWriterInv A = 1 ∧
      stationWriterInv A * (1 + A.adjoint.comp A) = 1 := by
  let B : Op H := A.adjoint.comp A
  have hB : IsSelfAdjoint B := A.isPositive_adjoint_comp_self.isSelfAdjoint
  have hsum : cfc (fun t : ℝ => 1 + t) B = 1 + B := calc
    _ = cfc (fun t : ℝ => 1 + id t) B :=
      cfc_congr (fun _ _ => rfl)
    _ = 1 + B := by
      rw [cfc_const_add (1 : ℝ) id B continuousOn_id hB, cfc_id ℝ B hB, map_one]
  change (1 + B) * cfc stationWriterInvSymbol B = 1 ∧
    cfc stationWriterInvSymbol B * (1 + B) = 1
  rw [← hsum]
  have hprod : cfc (fun t : ℝ => 1 + t) B * cfc stationWriterInvSymbol B = 1 := by
    rw [← cfc_mul (fun t : ℝ => 1 + t) stationWriterInvSymbol B
      (continuous_const.add continuous_id).continuousOn
      stationWriterInvSymbol_continuous.continuousOn, ← cfc_const_one ℝ B hB]
    apply cfc_congr
    intro t ht
    have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr A.isPositive_adjoint_comp_self) ht
    change (1 + t) * (1 + max 0 t)⁻¹ = 1
    rw [max_eq_right ht₀, mul_inv_cancel₀ (by positivity : 1 + t ≠ 0)]
  exact ⟨hprod, (cfc_commute_cfc stationWriterInvSymbol (fun t : ℝ => 1 + t) B).eq.trans hprod⟩

theorem stationWriterInv_mul (A : Between H K) :
    stationWriterInv A * (1 + A.adjoint.comp A) = 1 :=
  (stationWriterInv_identities A).2

theorem mul_stationWriterInv (A : Between H K) :
    (1 + A.adjoint.comp A) * stationWriterInv A = 1 :=
  (stationWriterInv_identities A).1

theorem stationWriterInv_norm_le (A : Between H K) : ‖stationWriterInv A‖ ≤ 1 := by
  unfold stationWriterInv
  apply norm_cfc_le zero_le_one
  intro t _
  have ht : 1 ≤ 1 + max 0 t := le_add_of_nonneg_right (le_max_left _ _)
  have hp : 0 < 1 + max 0 t := zero_lt_one.trans_le ht
  rw [stationWriterInvSymbol, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_le_one₀ hp).mpr ht

theorem stationWriterInv_comp_norm_le (A : Between H K) :
    ‖(2 : ℝ) • A.comp (stationWriterInv A)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  let x := stationWriterInv A y
  let z := A.adjoint (A x)
  have hy : x + z = y := by
    exact congrArg (fun M : Op H => M y) (mul_stationWriterInv A)
  have hinner : (⟪x, z⟫_ℂ).re = ‖A x‖ ^ 2 := by
    exact (congrArg Complex.re (A.adjoint_inner_right x (A x))).trans
      (inner_self_eq_norm_sq (𝕜 := ℂ) (A x))
  have hsq : (2 * ‖A x‖) ^ 2 ≤ ‖y‖ ^ 2 := by
    have hadd := norm_add_sq (𝕜 := ℂ) x z
    have hsub := norm_sub_sq (𝕜 := ℂ) x z
    change ‖x + z‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, z⟫_ℂ).re + ‖z‖ ^ 2 at hadd
    change ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, z⟫_ℂ).re + ‖z‖ ^ 2 at hsub
    rw [hinner, hy] at hadd
    rw [hinner] at hsub
    nlinarith [sq_nonneg ‖x - z‖]
  change ‖(2 : ℝ) • A x‖ ≤ 1 * ‖y‖
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), one_mul]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

theorem stationWriterInv_mem_closure (A : Between H K) (S : StarSubalgebra ℂ (Op H))
    (hA : A.adjoint.comp A ∈ S) : stationWriterInv A ∈ closure (S : Set (Op H)) := by
  let T := S.topologicalClosure
  let : IsClosed (T : Set (Op H)) := S.isClosed_topologicalClosure
  let B : T := ⟨A.adjoint.comp A, S.le_topologicalClosure hA⟩
  have hB : IsSelfAdjoint (T.subtype B) := A.isPositive_adjoint_comp_self.isSelfAdjoint
  have hB' : IsSelfAdjoint B := hB.of_map T.subtype Subtype.val_injective
  have hc := T.subtype.map_cfc stationWriterInvSymbol B
    stationWriterInvSymbol_continuous.continuousOn continuous_subtype_val hB' hB
  change cfc stationWriterInvSymbol (T.subtype B) ∈ T
  rw [← hc]
  exact (cfc stationWriterInvSymbol B).property

theorem stationWriterInv_exists_approx (A : Between H K) (S : StarSubalgebra ℂ (Op H))
    (hA : A.adjoint.comp A ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ∈ S, ‖A.comp R‖ ≤ 1 ∧
      ‖A.comp R - (2 : ℝ) • A.comp (stationWriterInv A)‖ < δ := by
  let ε := min (δ / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  let V : Between H K := (2 : ℝ) • A.comp (stationWriterInv A)
  have hV : ‖V‖ ≤ 1 := stationWriterInv_comp_norm_le A
  let R₀ : Op H := (1 - ε) • ((2 : ℝ) • stationWriterInv A)
  have hR₀ : R₀ ∈ closure (S : Set (Op H)) := by
    have h := stationWriterInv_mem_closure A S hA
    change stationWriterInv A ∈ S.topologicalClosure at h
    change R₀ ∈ S.topologicalClosure
    exact S.topologicalClosure.smul_mem
      (S.topologicalClosure.smul_mem h (2 : ℂ)) ((1 - ε : ℝ) : ℂ)
  have hcomp : A.comp R₀ = (1 - ε) • V := by
    simp only [R₀, V, ContinuousLinearMap.comp_smul]
  have hA₁ : 0 < 1 + ‖A‖ := by positivity
  obtain ⟨R, hR, hdist⟩ := Metric.mem_closure_iff.mp hR₀ (ε / (1 + ‖A‖))
    (div_pos hε hA₁)
  have herr : ‖A.comp R - A.comp R₀‖ < ε := by
    rw [dist_comm, dist_eq_norm] at hdist
    rw [← ContinuousLinearMap.comp_sub]
    calc
      _ ≤ ‖A‖ * ‖R - R₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + ‖A‖) * ‖R - R₀‖ := by
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < ε := (lt_div_iff₀' hA₁).mp hdist
  have hcomp_norm : ‖A.comp R₀‖ ≤ 1 - ε := by
    rw [hcomp, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hε₁)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hε₁) hV
  have hshift : ‖A.comp R₀ - V‖ ≤ ε := by
    rw [hcomp, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le hV
  refine ⟨R, hR, ?_, ?_⟩
  · calc
      ‖A.comp R‖ ≤ ‖A.comp R - A.comp R₀‖ + ‖A.comp R₀‖ := by
        simpa only [add_comm] using norm_le_insert' (A.comp R) (A.comp R₀)
      _ ≤ 1 := by linarith
  · change ‖A.comp R - V‖ < δ
    calc
      _ ≤ ‖A.comp R - A.comp R₀‖ + ‖A.comp R₀ - V‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ := by linarith

end QG.Scalar.Measurements.Stations
