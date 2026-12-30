import QG.Scalar.Measurements.Area.Synthesis.MeshGrid

/-! Price control for the real multiplier at the deterministic physical
Weyl labels on the bounded exterior centre support. -/

noncomputable section

open Filter MeasureTheory Finset QG.Boson QG.Recognition

namespace QG.Scalar.Measurements.Area.Synthesis

theorem mesh_vertex_coordinate_bound {ι α : Type*} [Fintype ι] {N : ℕ}
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (j : ι → MeshCoordinate N)
    (a : α → ι → ℝ) (D : Finset α) (ha : ∀ k ∈ D, ‖a k‖ ≤ 1) :
    ‖meshPoint ρ j + ∑ k ∈ D, δ • a k‖ ≤ ρ * N + δ * D.card := by
  have hz : ‖meshPoint ρ j‖ ≤ ρ*N := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simpa only [Real.norm_eq_abs] using meshPoint_bound hρ j i
  have hs : ‖∑ k ∈ D, δ • a k‖ ≤ δ * D.card := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => δ) fun k hk => ?_).trans_eq ?_)
    · rw [norm_smul, Real.norm_of_nonneg hδ]
      exact (mul_le_mul_of_nonneg_left (ha k hk) hδ).trans_eq (mul_one _)
    · rw [sum_const, nsmul_eq_mul, mul_comm]
  exact (norm_add_le _ _).trans (add_le_add hz hs)

theorem whiteLinear_finset_smul_ae {ι : Type*} (b : WhiteBasis) (u : ι → realFrameSpace)
    (v : ι → ℝ) (s : Finset ι) :
    ∀ᵐ y ∂Gaussian.law, whiteLinear b (∑ i ∈ s, v i • u i) y =
      ∑ i ∈ s, v i * whiteLinear b (u i) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have h0 : whiteLinear b 0 = 0 := by
      simpa only [zero_smul] using whiteLinear_smul b 0 (0 : realFrameSpace)
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 Gaussian.law
  | @insert i s hi ih =>
    rw [sum_insert hi, whiteLinear_add, whiteLinear_smul]
    filter_upwards [Lp.coeFn_add (v i • whiteLinear b (u i))
      (whiteLinear b (∑ j ∈ s, v j • u j)), Lp.coeFn_smul (v i) (whiteLinear b (u i)), ih]
      with y hy hI hS
    simp only [hy, Pi.add_apply, hI, Pi.smul_apply, smul_eq_mul, hS, sum_insert hi]

/-- A clipped white centre and bounded deterministic coordinates give
a logarithmic bound on the real exponent of the left multiplier. -/
theorem mesh_real_multiplier_cut {ι : Type*} [Fintype ι] (b : WhiteBasis)
    (u : ι → realFrameSpace) (v : ι → ℝ) (uV : realFrameSpace)
    (E : Set (ℕ → ℝ)) {P Q R : ℝ} (hP : 0 ≤ P)
    (hClip : ∀ᵐ y ∂Gaussian.law, y ∈ E → ∀ i, |whiteLinear b (u i) y| ≤ P)
    (hv : ‖v‖ ≤ Q) (huV : ‖uV‖ ≤ R) :
    ∀ᵐ y ∂Gaussian.law, y ∈ E →
      -whiteLinear b (∑ i, v i • u i) y / 2 + ‖uV‖^2 / 4 ≤
        (Fintype.card ι : ℝ) * (P * Q) / 2 + R^2 / 4 := by
  filter_upwards [hClip, whiteLinear_finset_smul_ae b u v univ] with y hy hLin hE
  rw [hLin]
  have hA : -(∑ i, v i * whiteLinear b (u i) y) ≤ (Fintype.card ι : ℝ) * (P * Q) := by
    calc
      _ ≤ |∑ i, v i * whiteLinear b (u i) y| := neg_le_abs _
      _ ≤ ∑ i, |v i * whiteLinear b (u i) y| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le univ (fun i => v i * whiteLinear b (u i) y)
      _ ≤ ∑ _ : ι, P * Q := sum_le_sum fun i _ => by
        rw [abs_mul, mul_comm]
        exact mul_le_mul (hy hE i) ((norm_le_pi_norm v i).trans hv) (abs_nonneg _) hP
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hB : ‖uV‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) huV _
  linarith only [hA, hB]

end QG.Scalar.Measurements.Area.Synthesis
