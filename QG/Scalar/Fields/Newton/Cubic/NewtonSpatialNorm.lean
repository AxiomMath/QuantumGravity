import QG.Spectral.Powers

/-! Bounds for powers of a centered spatial norm from coordinate graphs. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The centered spatial norm on one joint resolution is controlled by
the three coordinate graphs at the same power. -/
theorem newton_spatial_norm {H : Hilbert} (A : Spectral H Four) (P : Space3)
    (n : ℕ) (v : H.E) (w : Fin 3 → H.E)
    (hw : ∀ j, Graph (A.mult fun p => ((p.2 j - P j : ℝ) : ℂ)^n) v (w j)) :
    ∃ z, Graph (A.mult fun p => (‖p.2 - P‖ : ℂ)^n) v z ∧
      ‖z‖ ≤ (3 : ℝ)^n * ∑ j, ‖w j‖ := by
  let f (j : Fin 3) (p : Four) : ℂ := ((p.2 j - P j : ℝ) : ℂ)^n
  let g (j : Fin 3) (p : Four) : ℂ := ‖f j p‖
  let r (p : Four) : ℂ := (‖p.2 - P‖ : ℂ)^n
  have hf (j : Fin 3) : Measurable (f j) :=
    (Complex.continuous_ofReal.measurable.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable.comp measurable_snd).sub
        measurable_const)).pow_const _
  have hg (j : Fin 3) : Measurable (g j) := Complex.continuous_ofReal.measurable.comp (hf j).norm
  have hr : Measurable r := by unfold r; fun_prop
  have hModulus (j : Fin 3) : ∃ u, Graph (A.mult (g j)) v u ∧ ‖u‖ ≤ ‖w j‖ := by
    simpa only [one_mul] using
      graphOfDomination (hg j) (hf j) (hw j) zero_le_one
        (ae_of_all _ fun p => by
          simp only [g, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), one_mul, le_rfl])
  choose u hu huN using hModulus
  have hMeasSum (s : Finset (Fin 3)) : Measurable (∑ j ∈ s, g j) := by
    simpa only [← Finset.sum_apply] using Finset.measurable_sum s (fun j _ => hg j)
  have hGraphSum (s : Finset (Fin 3)) : Graph (A.mult (∑ j ∈ s, g j)) v (∑ j ∈ s, u j) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change Graph (A.mult (fun _ : Four => (0 : ℂ))) v 0
        simpa only [zero_smul] using graphConst A v 0
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj]
        exact graphAdd (hg j) (hMeasSum s) (hu j) ih
  have hSumNorm (p : Four) : ‖(∑ j, g j) p‖ = ∑ j : Fin 3, ‖(p.2 - P) j‖^n := by
    rw [Finset.sum_apply]
    change ‖∑ j, (‖f j p‖ : ℂ)‖ = _
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (f j p))]
    change (∑ j, ‖f j p‖) = ∑ j : Fin 3, ‖p.2 j - P j‖^n
    simp only [f, norm_pow, Complex.norm_real]
  have hDom (p : Four) : ‖r p‖ ≤ (3 : ℝ)^n * ‖(∑ j, g j) p‖ := by
    let q : Space3 := p.2 - P
    obtain ⟨j, hj, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => ‖q i‖) Finset.univ_nonempty
    have hSq : (∑ i : Fin 3, ‖q i‖^2) ≤ 3 * ‖q j‖^2 := by
      calc
        _ ≤ ∑ _ : Fin 3, ‖q j‖^2 :=
          Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hMax i hi) 2
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
    have hNorm : ‖q‖ ≤ 3 * ‖q j‖ := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by positivity, hSq.trans ?_⟩
      nlinarith only [sq_nonneg ‖q j‖]
    rw [hSumNorm]
    change ‖(‖q‖ : ℂ)^n‖ ≤ (3 : ℝ)^n * ∑ i : Fin 3, ‖q i‖^n
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]
    calc
      _ ≤ (3 * ‖q j‖)^n := pow_le_pow_left₀ (norm_nonneg _) hNorm n
      _ = (3 : ℝ)^n * ‖q j‖^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg (q i)) n) hj) (by positivity)
  obtain ⟨z, hz, hzN⟩ := graphOfDomination hr (hMeasSum Finset.univ)
    (hGraphSum Finset.univ) (by positivity : 0 ≤ (3 : ℝ)^n) (ae_of_all _ hDom)
  exact ⟨z, hz, hzN.trans (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => huN j)) (by positivity))⟩

end QG.Scalar.Fields
