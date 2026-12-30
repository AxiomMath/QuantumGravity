import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeDecay
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Affine transport of rectangular derivatives from the physical cube. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

/-- The affine map from the dimensionless unit chart to the physical
rectangle, with a separate side length in each coordinate. -/
def relativeEntry_wickShellCubeChart {d : ℕ} (o w x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => o j + w j * x j

private theorem wickShell_affine_update {d : ℕ} (o w x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    relativeEntry_wickShellCubeChart o w (Function.update x i t) =
      Function.update (relativeEntry_wickShellCubeChart o w x) i (o i + w i * t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [relativeEntry_wickShellCubeChart]
  · simp [relativeEntry_wickShellCubeChart, Function.update_of_ne hj]

private def wickShell_widthPower {d : ℕ} (w : Fin d → ℝ) (a : Fin d → Fin 3) : ℂ :=
  ∏ j, (w j : ℂ)^(a j : ℕ)

private theorem wickShell_widthPower_update {d : ℕ} (w : Fin d → ℝ)
    (a : Fin d → Fin 3) (i : Fin d) (hi : (a i : ℕ) < 2) :
    wickShell_widthPower w (Function.update a i ⟨(a i : ℕ)+1, by omega⟩) =
      (w i : ℂ) * wickShell_widthPower w a := by
  let b := Function.update a i (⟨(a i : ℕ)+1, by omega⟩ : Fin 3)
  have hErase :
      (∏ j ∈ Finset.univ.erase i, (w j : ℂ)^(b j : ℕ)) =
        ∏ j ∈ Finset.univ.erase i, (w j : ℂ)^(a j : ℕ) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [show b j = a j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  change wickShell_widthPower w b = _
  unfold wickShell_widthPower
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (w j : ℂ)^(b j : ℕ)) (Finset.mem_univ i),
    hErase, ← Finset.mul_prod_erase Finset.univ (fun j => (w j : ℂ)^(a j : ℕ)) (Finset.mem_univ i)]
  simp only [b, Function.update_self, pow_succ]
  ring

/-- Differentiating the chart multiplies the partial derivative of
multi-order `a` by the corresponding product of side lengths. -/
def relativeEntry_wickShell_affineDerivatives {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (o w : Fin d → ℝ) :
    WickShellRectangularDerivatives (f ∘ relativeEntry_wickShellCubeChart o w) := by
  refine ⟨fun a x => wickShell_widthPower w a * J.jet a (relativeEntry_wickShellCubeChart o w x),
    ?_, ?_, ?_⟩
  · funext x
    simp [wickShell_widthPower, J.zero]
  · intro a
    apply Continuous.const_mul
    apply (J.continuous a).comp
    unfold relativeEntry_wickShellCubeChart
    exact continuous_pi fun j => continuous_const.add (continuous_const.mul (continuous_apply j))
  · intro a i hi x t
    let b := Function.update a i (⟨(a i : ℕ)+1, by omega⟩ : Fin 3)
    let p := relativeEntry_wickShellCubeChart o w x
    have hLinear : HasDerivAt (fun u : ℝ => o i + w i * u) (w i) t := by
      simpa using (((hasDerivAt_id t).const_mul (w i)).const_add (o i))
    have h := ((J.derivative a i hi p (o i + w i * t)).scomp t hLinear).const_mul
      (wickShell_widthPower w a)
    have hChain : wickShell_widthPower w a *
        ((w i : ℝ) • J.jet b (Function.update p i (o i + w i*t))) =
          wickShell_widthPower w b * J.jet b (relativeEntry_wickShellCubeChart o w
            (Function.update x i t)) := by
      rw [wickShell_affine_update, wickShell_widthPower_update w a i hi, Complex.real_smul]
      ring
    rw [hChain] at h
    simpa only [Function.comp_def, wickShell_affine_update, p] using h

/-- A common mixed-derivative bound on a physical rectangle transports
into the unit-cube bound with a factor `max 1 (w j)^2` per side. -/
theorem relativeEntry_wickShell_affineDecay {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (o w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ a x, (∀ j, x j ∈ Icc (o j) (o j+w j)) → ‖J.jet a x‖ ≤ M)
    (n : Fin d → ℕ) :
    ‖relativeEntry_wickShellCubeCoeff (f ∘ relativeEntry_wickShellCubeChart o w) n‖ ≤
      (24 : ℝ)^d * ((∏ j, max 1 ((w j)^2)) * M) *
        ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let P : ℝ := ∏ j, max 1 ((w j)^2)
  have hP : 0 ≤ P := Finset.prod_nonneg fun j _ => le_trans zero_le_one (le_max_left _ _)
  apply relativeEntry_wickShell_derivativeDecay (relativeEntry_wickShell_affineDerivatives J o w)
    (M := P * M) (mul_nonneg hP hM) _ n
  intro a x hx
  have hImg : ∀ j, relativeEntry_wickShellCubeChart o w x j ∈ Icc (o j) (o j+w j) := by
    intro j
    refine ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg (hw j).le (hx j).1)
    · exact add_le_add (le_refl (o j)) (mul_le_of_le_one_right (hw j).le (hx j).2)
  change ‖wickShell_widthPower w a * J.jet a (relativeEntry_wickShellCubeChart o w x)‖ ≤ P*M
  rw [norm_mul]
  have hPow : ‖wickShell_widthPower w a‖ ≤ P := by
    unfold wickShell_widthPower P
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw j)]
    have hp : (a j : ℕ) = 0 ∨ (a j : ℕ) = 1 ∨ (a j : ℕ) = 2 := by omega
    rcases hp with h | h | h
    · rw [h, pow_zero]
      exact le_max_left _ _
    · rw [h, pow_one]
      by_cases hj : w j ≤ 1
      · exact hj.trans (le_max_left _ _)
      · exact (by nlinarith [show 1 < w j by linarith] : w j ≤ (w j)^2).trans
          (le_max_right _ _)
    · rw [h]
      exact le_max_right _ _
  exact mul_le_mul hPow (hJ _ _ hImg) (norm_nonneg _) hP

end QG.Scalar.Fields
