import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The spatial Euler operator preserves the compact physical decay class. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

/-- The derivative at zero of the mass-preserving spatial dilation. -/
def physicalTraceEuler (f : Space3 → ℂ) (x : Space3) : ℂ :=
  (-3 : ℝ) • f x - fderiv ℝ f x x

/-- Repeated spatial density derivatives under mass-preserving dilations. -/
def physicalTraceEulerIterate (f : Space3 → ℂ) : ℕ → Space3 → ℂ
  | 0 => f
  | n + 1 => physicalTraceEuler (physicalTraceEulerIterate f n)

private theorem euler_bracket_pos (x : Space3) : 0 < ScalarModel.bracket x := by
  unfold ScalarModel.bracket
  positivity

private theorem euler_norm_le_bracket (x : Space3) : ‖x‖ ≤ ScalarModel.bracket x := by
  unfold ScalarModel.bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem euler_id_high_deriv (j : ℕ) (hj : 2 ≤ j) (x : Space3) :
    ‖iteratedFDeriv ℝ j (fun y : Space3 => y) x‖ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2 + k = (k + 1) + 1 by omega, ← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ (fun y : Space3 => y) = fun _ => ContinuousLinearMap.id ℝ Space3 from
      funext fun _ => fderiv_id, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

/-- One Euler application retains the decay orders of every spatial derivative. -/
theorem physicalTraceEuler_spatial_decay {ι : Type*} {I : Set ι} {F : ι → Space3 → ℂ}
    (hSmooth : ∀ t ∈ I, ContDiff ℝ ∞ (F t))
    {C : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n)
    (hBound : ∀ n, ∀ t ∈ I, ∀ x, ‖iteratedFDeriv ℝ n (F t) x‖ ≤
      C n / ScalarModel.bracket x ^ (4 + n)) :
    ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ x, ‖iteratedFDeriv ℝ n (physicalTraceEuler (F t)) x‖ ≤
      B / ScalarModel.bracket x ^ (4 + n) := by
  intro n
  let B (i : ℕ) : ℝ := (n.choose i : ℝ) * C (i + 1)
  refine ⟨3 * C n + ∑ i ∈ Finset.range (n + 1), B i,
    add_nonneg (mul_nonneg (by norm_num) (hC n))
      (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC (i+1))), ?_⟩
  intro t ht x
  let f := F t
  let w := ScalarModel.bracket x
  have hw : 0 < w := euler_bracket_pos x
  have hs := hSmooth t ht
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hs.fderiv_right (m := ∞) (by simp)
  have hv : ContDiff ℝ ∞ (fun y : Space3 => fderiv ℝ f y y) := hd.clm_apply contDiff_id
  have hScalar : ‖iteratedFDeriv ℝ n ((-3 : ℝ) • f) x‖ ≤ 3 * C n / w ^ (4+n) := by
    have hEq : iteratedFDeriv ℝ n ((-3 : ℝ) • f) x =
        (-3 : ℝ) • iteratedFDeriv ℝ n f x := by
      exact iteratedFDeriv_const_smul_apply (hs.contDiffAt.of_le (by simp))
    rw [hEq, norm_smul, show ‖(-3 : ℝ)‖ = 3 by norm_num, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hBound n t ht x) (by norm_num)
  have hProduct :=
    norm_iteratedFDeriv_clm_apply (n := n) hd (contDiff_id (𝕜 := ℝ) (E := Space3)) x (by simp)
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : Space3 => y) x‖ ≤ B i / w ^ (4 + n) := by
    have hin : i ≤ n := by simpa using hi
    rw [norm_iteratedFDeriv_fderiv, mul_assoc]
    dsimp only [B]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain he | he | he : i = n ∨ i + 1 = n ∨ 2 ≤ n - i := by omega
    · subst i
      rw [Nat.sub_self, norm_iteratedFDeriv_zero]
      calc
        _ ≤ (C (n + 1) / w ^ (4 + (n + 1))) * w :=
          mul_le_mul (hBound (n + 1) t ht x) (euler_norm_le_bracket x)
            (norm_nonneg _) (div_nonneg (hC _) (pow_nonneg hw.le _))
        _ = _ := by rw [show 4 + (n + 1) = (4 + n) + 1 by omega, pow_succ]; field_simp
    · rw [show n - i = 1 by omega, norm_iteratedFDeriv_one,
        show fderiv ℝ (fun y : Space3 => y) x = ContinuousLinearMap.id ℝ Space3 from fderiv_id,
        ContinuousLinearMap.norm_id,
        mul_one, he]
      exact hBound n t ht x
    · rw [euler_id_high_deriv _ he, mul_zero]
      exact div_nonneg (hC _) (by positivity)
  have hSub : iteratedFDeriv ℝ n (physicalTraceEuler f) x =
      iteratedFDeriv ℝ n ((-3 : ℝ) • f) x -
        iteratedFDeriv ℝ n (fun y : Space3 => fderiv ℝ f y y) x :=
    iteratedFDeriv_sub_apply (hs.const_smul (-3 : ℝ) |>.contDiffAt.of_le (by simp))
      (hv.contDiffAt.of_le (by simp))
  rw [hSub, add_div, Finset.sum_div]
  exact (norm_sub_le _ _).trans (add_le_add hScalar
    (hProduct.trans (Finset.sum_le_sum hTerm)))

/-- All Euler iterates stay in the compact spatial decay class. -/
theorem physicalTraceEulerIterate_spatial_decay {ι : Type*} {I : Set ι} {F : ι → Space3 → ℂ}
    (hSmooth : ∀ t ∈ I, ContDiff ℝ ∞ (F t))
    (hBound : ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ x, ‖iteratedFDeriv ℝ n (F t) x‖ ≤
      B / ScalarModel.bracket x ^ (4 + n)) (p : ℕ) :
    (∀ t ∈ I, ContDiff ℝ ∞ (physicalTraceEulerIterate (F t) p)) ∧
    ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ‖iteratedFDeriv ℝ n (physicalTraceEulerIterate (F t) p) x‖ ≤ B / ScalarModel.bracket x ^ (4 + n) := by
  induction p with
  | zero => exact ⟨hSmooth, hBound⟩
  | succ p ih =>
    obtain ⟨hs, hB⟩ := ih
    choose B hB₀ hB₁ using hB
    refine ⟨fun t ht => ?_, physicalTraceEuler_spatial_decay hs hB₀ hB₁⟩
    have hf := hs t ht
    exact (hf.const_smul (-3 : ℝ)).sub ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id)

/-- Euler densities and their L¹ envelopes are uniform across the supplied family. -/
theorem physicalTraceEulerIterate_integrable {ι : Type*} {I : Set ι} {F : ι → Space3 → ℂ}
    (hSmooth : ∀ t ∈ I, ContDiff ℝ ∞ (F t))
    (hBound : ∀ n, ∃ B ≥ (0 : ℝ), ∀ t ∈ I, ∀ x, ‖iteratedFDeriv ℝ n (F t) x‖ ≤
      B / ScalarModel.bracket x ^ (4 + n)) (p : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ I, Integrable (physicalTraceEulerIterate (F t) p) ∧
      ∫ x, ‖physicalTraceEulerIterate (F t) p x‖ ≤ B := by
  obtain ⟨hs, hb⟩ := physicalTraceEulerIterate_spatial_decay hSmooth hBound p
  obtain ⟨B, hB, h⟩ := hb 0
  have hi : Integrable (fun x : Space3 => B / ScalarModel.bracket x ^ 4) := by
    simpa only [div_eq_mul_inv, radialDecayWeight] using radialDecayWeight_integrable.const_mul B
  refine ⟨∫ x : Space3, B / ScalarModel.bracket x ^ 4,
    integral_nonneg (fun x => div_nonneg hB (pow_nonneg (euler_bracket_pos x).le _)),
    fun t ht => ?_⟩
  have hp (x : Space3) : ‖physicalTraceEulerIterate (F t) p x‖ ≤ B / ScalarModel.bracket x ^ 4 := by
    simpa only [norm_iteratedFDeriv_zero, Nat.add_zero] using h t ht x
  have hInt := hi.mono' (hs t ht).continuous.aestronglyMeasurable (.of_forall hp)
  exact ⟨hInt, integral_mono hInt.norm hi hp⟩

end QG.Scalar.Geometry
