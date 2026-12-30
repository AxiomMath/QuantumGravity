import QG.Scalar.Integration.SlowRows.RegisteredSlowShape
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeCoefficient

/-! The three physical cube widths pay the scalar shape normalization. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields

set_option autoImplicit false

/-- The positive leg sizes put the weights, radii and aperture parameters
in the fixed shape range. -/
theorem slow_shape_parameters {s : ℝ} (hs : 0 < s) (ρ : Fin 3 → ℝ)
    (hρ : ∀ j, 0 < ρ j) (h : ∀ j, ρ j ≤ 4 / s) :
    slowShapeParameters s ρ ∈ slowShapeRange := by
  have hSum : 0 < ∑ j, ρ j := Finset.sum_pos (fun j _ => hρ j) Finset.univ_nonempty
  simp only [slowShapeRange, slowShapeParameters, mem_ofPred_eq, mem_Icc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨div_nonneg (hρ j).le hSum.le, (div_le_iff₀ hSum).mpr ?_⟩
    rw [one_mul]
    exact Finset.single_le_sum (fun i _ => (hρ i).le) (Finset.mem_univ j)
  · rw [← Finset.sum_div, div_self hSum.ne']
  · intro j
    refine ⟨mul_nonneg hs.le (hρ j).le, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hs).mp (h j)
  · intro j
    exact ⟨le_min (by norm_num) (by positivity [hρ j]), min_le_left _ _⟩

private theorem slow_cube_width_product (ρ : Fin 3 → ℝ) (hρ : ∀ j, 0 < ρ j) :
    (∏ j, Real.sqrt (wickVertexCubeWidths ρ j)) =
      Real.sqrt (∏ j, ρ j) * ∏ j, ρ j := by
  let f (j : Fin 9) := Real.sqrt (wickVertexCubeWidths ρ j)
  calc
    _ = ∏ p : Fin 3 × Axis, f (wickVertexCubeAxis p) := (wickVertexCubeAxis.prod_comp f).symm
    _ = ∏ j : Fin 3, ∏ _ : Axis, Real.sqrt (ρ j) := by
      rw [Fintype.prod_prod_type]
      simp only [f, wickVertexCubeWidths, Equiv.symm_apply_apply]
    _ = _ := by
      have hCube (j : Fin 3) : Real.sqrt (ρ j) ^ 3 = Real.sqrt (ρ j) * ρ j := calc
        _ = Real.sqrt (ρ j) * (Real.sqrt (ρ j))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hρ j).le]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hCube, Finset.prod_mul_distrib]
      rw [Real.sqrt_prod _ (fun j _ => (hρ j).le)]

/-- The product of square roots of the nine physical widths cancels the
shape denominator and leaves an inverse-fourth-power bound. -/
theorem slow_cube_volume {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    (ρ : Fin 3 → ℝ) (hρ : ∀ j, 0 < ρ j) (h : ∀ j, ρ j ≤ 4 / s) :
    slowShapeFactor ρ *
      (∏ j, Real.sqrt (wickVertexCubeWidths (fun l => ρ l * (1 / (N : ℝ))) j)) ≤ 768 / s^4 := by
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hInv : 1 / (N : ℝ) ≤ 1 := by
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hN₁
  have hWidths : (∏ j, Real.sqrt (wickVertexCubeWidths (fun l => ρ l * (1 / (N : ℝ))) j)) ≤
      ∏ j, Real.sqrt (wickVertexCubeWidths ρ j) := by
    apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
    intro j _
    apply Real.sqrt_le_sqrt
    exact mul_le_of_le_one_right (hρ _).le hInv
  have hSum₀ : 0 ≤ ∑ j, ρ j := Finset.sum_nonneg (fun j _ => (hρ j).le)
  have hProd₀ : 0 < ∏ j, ρ j := Finset.prod_pos (fun j _ => hρ j)
  have hRoot : 0 < Real.sqrt (∏ j, ρ j) := Real.sqrt_pos.2 hProd₀
  have hFactor : 0 ≤ slowShapeFactor ρ := div_nonneg hSum₀ hRoot.le
  have hSum : (∑ j, ρ j) ≤ 12 / s := calc
    _ ≤ ∑ _ : Fin 3, 4 / s := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
  have hProd : (∏ j, ρ j) ≤ (4 / s)^3 := calc
    _ ≤ ∏ _ : Fin 3, 4 / s := Finset.prod_le_prod₀ (fun j _ => (hρ j).le) (fun j _ => h j)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ slowShapeFactor ρ * (∏ j, Real.sqrt (wickVertexCubeWidths ρ j)) :=
      mul_le_mul_of_nonneg_left hWidths hFactor
    _ = (∑ j, ρ j) * (∏ j, ρ j) := by
      rw [slow_cube_width_product ρ hρ, slowShapeFactor, ← mul_assoc, div_mul_cancel₀ _ hRoot.ne']
    _ ≤ (12 / s) * (4 / s)^3 := mul_le_mul hSum hProd hProd₀.le (by positivity)
    _ = _ := by ring

end QG.Scalar.Integration.RegisteredSplitting
