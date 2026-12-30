import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialJet
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTensor
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulateJet

/-! Physical weighted first derivatives of the two division error terms. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

set_option autoImplicit false

theorem pilotGrazingDivisionJet {V : Set 𝓢(Space3, ℂ)} (hV : IsCompact V) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ y p : Space3, ‖y‖ ≤ R → ‖p‖ ≤ 2 →
    ∀ g ∈ V, ∀ {u : Space3 → ℂ}, ContDiff ℝ ∞ u → ∀ {B : ℝ}, 0 ≤ B →
    (∀ n : ℕ, n ≤ 4 → ∀ x, (1+‖x‖)^6 * ‖iteratedFDeriv ℝ n u x‖ ≤ B) →
    ∀ (i j : Axis) (a b : ℂ),
      let H := fun x => a * (grazingPolynomialTensor i j u x + b * pilotGrazingModulate l y p g x)
      ContDiff ℝ ∞ H ∧ ∀ n : ℕ, n ≤ 1 → ∀ x,
        (1+‖x‖)^4 * ‖iteratedFDeriv ℝ n H x‖ ≤ C*‖a‖*(B + l^2*‖b‖) := by
  obtain ⟨P, hP, polynomial⟩ := pilotGrazingPolynomialJet
  obtain ⟨M, _, modulate⟩ := pilotGrazingModulateJet hV 4 1
  let C := max P ((1+R)^4*M)
  refine ⟨C, hP.trans (le_max_left _ _), ?_⟩
  intro l hl y p hy hp g hg u hu B hB hBound i j a b H
  let T := grazingPolynomialTensor i j u
  let G := pilotGrazingModulate l y p g
  have hT : ContDiff ℝ ∞ T := (pilotGrazingOddTensor hu).smooth i j
  have hG : ContDiff ℝ ∞ G := pilotGrazingModulate_smooth l y p g
  have hbG : ContDiff ℝ ∞ (fun v => b • G v) := hG.const_smul b
  have hSum : ContDiff ℝ ∞ (fun v => T v + b • G v) := hT.add hbG
  refine ⟨hSum.const_smul a, fun n hn x => ?_⟩
  have hShift : ‖x-y‖ ≤ ‖l • (x-y)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hl)]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  have hWeight : 1+‖x‖ ≤ (1+R)*(1+‖l • (x-y)‖) := by
    have hTriangle : ‖x‖ ≤ ‖x-y‖ + ‖y‖ :=
      by simpa only [sub_add_cancel] using norm_add_le (x-y) y
    calc
      _ ≤ 1+R+‖l • (x-y)‖ := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (zero_le_one.trans hR) (norm_nonneg (l • (x-y)))]
  have hTensorJet : (1+‖x‖)^4 * ‖iteratedFDeriv ℝ n T x‖ ≤ C*B :=
    (polynomial hu hB hBound i j n hn x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
  have hModulatedJet : (1+‖x‖)^4 * ‖iteratedFDeriv ℝ n G x‖ ≤ C*l^2 := by
    calc
      _ ≤ ((1+R)*(1+‖l • (x-y)‖))^4 * ‖iteratedFDeriv ℝ n G x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hWeight _) (norm_nonneg _)
      _ = (1+R)^4 * ((1+‖l • (x-y)‖)^4 * ‖iteratedFDeriv ℝ n G x‖) := by
        rw [mul_pow, mul_assoc]
      _ ≤ (1+R)^4 * (M*l^2) :=
        mul_le_mul_of_nonneg_left (modulate hl y p hp g hg n hn x)
          (pow_nonneg (add_nonneg zero_le_one (zero_le_one.trans hR)) _)
      _ = ((1+R)^4*M)*l^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg l)
  change (1+‖x‖)^4 *
      ‖iteratedFDeriv ℝ n (fun v => a • (T v + b • G v)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hSum.of_le (by simp)).contDiffAt, norm_smul,
    fun_iteratedFDeriv_add_apply (hT.of_le (by simp)).contDiffAt (hbG.of_le (by simp)).contDiffAt,
    iteratedFDeriv_const_smul_apply' (hG.of_le (by simp)).contDiffAt]
  calc
    _ ≤ (1+‖x‖)^4 * (‖a‖ *
        (‖iteratedFDeriv ℝ n T x‖ + ‖b • iteratedFDeriv ℝ n G x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
        (by positivity)
    _ = ‖a‖ * ((1+‖x‖)^4 * ‖iteratedFDeriv ℝ n T x‖ +
        ‖b‖ * ((1+‖x‖)^4 * ‖iteratedFDeriv ℝ n G x‖)) := by rw [norm_smul]; ring
    _ ≤ ‖a‖ * (C*B + ‖b‖ * (C*l^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hTensorJet (mul_le_mul_of_nonneg_left hModulatedJet (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
