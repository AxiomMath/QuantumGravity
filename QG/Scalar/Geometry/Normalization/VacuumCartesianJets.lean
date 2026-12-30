import QG.Scalar.Geometry.Normalization.VacuumMixedThirdJet

/-! Bridge between the Cartesian and Fréchet derivatives of a
conformal profile. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

theorem iteratedFDeriv_partialD_right {h : Function3} {k : ℕ}
    (hh : ContDiff ℝ ((k : ℕ∞ω) + 1) h) (i : Axis) (z : Space3) (m : Fin k → Space3) :
    iteratedFDeriv ℝ k (partialD h i) z m =
      iteratedFDeriv ℝ (k + 1) h z (Fin.snoc m (axis i)) := by
  let E := ContinuousLinearMap.apply ℝ ℝ (axis i)
  have hf : ContDiff ℝ k (fderiv ℝ h) := hh.fderiv_right (by rfl)
  change iteratedFDeriv ℝ k (E ∘ fderiv ℝ h) z m = _
  rw [E.iteratedFDeriv_comp_left hf.contDiffAt le_rfl,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  rfl

theorem partialD₂_eq_fderiv₂_apply {h : Function3} (hh : ContDiff ℝ 2 h)
    (i j : Axis) (z : Space3) :
    partialD (partialD h i) j z = fderiv ℝ (fderiv ℝ h) z (axis j) (axis i) := by
  have he := iteratedFDeriv_partialD_right (k := 1) hh i z (fun _ => axis j)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_two_apply] at he
  exact he

theorem partialD₃_eq_frechet {h : Function3} (hh : ContDiff ℝ 3 h)
    (i j k : Axis) (z : Space3) :
    partialD (partialD (partialD h i) j) k z =
      iteratedFDeriv ℝ 3 h z (Fin.snoc (Fin.snoc (fun _ : Fin 1 => axis k) (axis j)) (axis i)) := by
  have hD := iteratedFDeriv_partialD_right (k := 1) (partialD_smooth (m := 2) hh i)
    j z (fun _ => axis k)
  rw [iteratedFDeriv_one_apply] at hD
  exact hD.trans (iteratedFDeriv_partialD_right (k := 2) hh i z _)

theorem partialD₄_eq_frechet {h : Function3} (hh : ContDiff ℝ 4 h)
    (i j k l : Axis) (z : Space3) :
    partialD (partialD (partialD (partialD h i) j) k) l z =
      iteratedFDeriv ℝ 4 h z
        (Fin.snoc (Fin.snoc (Fin.snoc (fun _ : Fin 1 => axis l) (axis k)) (axis j)) (axis i)) := by
  rw [partialD₃_eq_frechet (partialD_smooth (m := 3) hh i),
    iteratedFDeriv_partialD_right (k := 3) hh i z]

theorem norm_partialD₄_le_norm_frechet {h : Function3} (hh : ContDiff ℝ 4 h)
    (i j k l : Axis) (z : Space3) :
    ‖partialD (partialD (partialD (partialD h i) j) k) l z‖ ≤ ‖iteratedFDeriv ℝ 4 h z‖ := by
  rw [partialD₄_eq_frechet hh]
  apply ContinuousMultilinearMap.unit_le_opNorm
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro n
  have haxis (q : Axis) : ‖axis q‖ ≤ 1 := by simp [axis, PiLp.norm_single]
  fin_cases n <;> first | exact haxis l | exact haxis k | exact haxis j | exact haxis i

/-- Vanishing cubic Cartesian derivatives at a nonnegative vacuum zero. -/
theorem vacuum_partialD₃_zero {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (i j k : Axis) :
    partialD (partialD (partialD h i) j) k z = 0 := by
  rw [partialD₃_eq_frechet (hh.of_le (by decide))]
  exact vacuum_iteratedFDeriv_three_zero hh hn he hz _

end QG.Scalar.Geometry
