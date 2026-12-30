import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedRows

/-! Small lab-energy band prices for both physical marked rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem phaseTwo_mass_ne_top : phaseTwo univ ≠ ⊤ := by
  let : IsFiniteMeasure phaseTwo := by
    unfold phaseTwo solid
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  exact measure_ne_top _ _

private theorem solid_mass_ne_top : solid univ ≠ ⊤ := by
  unfold solid
  exact measure_ne_top _ _

/-- The original squared normalized row retains its small-energy power
uniformly on the physical occupation measure in every marked slot. -/
theorem exists_fixedTotalOriginalMark_small_square_row (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ (a : Fin 3) (i j : Axis),
        FixedTotalMarkedSquareRow (fixedTotalOriginalMarkNormalized A c a i j) D
          (C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (6 : ℕ))) := by
  obtain ⟨K, hK, hrow⟩ := exists_energyNormalized_originalMark_exact_square_row_bound A c hA
  obtain ⟨J, hJ, hmass⟩ := exists_markedMassLog_lab_bound c.mass⁻¹ (inv_pos.mpr (planck_pos c)) 3
  let C := ENNReal.ofReal (K * J) * phaseTwo univ * solid univ
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top phaseTwo_mass_ne_top) solid_mass_ne_top
  refine ⟨1 / c.mass⁻¹, by positivity [planck_pos c], C, hC, ?_⟩
  intro D hD a i j
  let N (z : Shell 2 × Shell 3) : ℂ := energyNormalizedOriginalMark A c z.1 z.2 i j
  have hN : Measurable N :=
    Complex.continuous_ofReal.measurable.comp (measurable_energyNormalizedOriginalMark A c i j)
  apply FixedTotalMarkedSquareRow.output_permute hN _ (markedOutputPermutation a)
  apply fixedTotalMarkedSquareRow_of_chart hN
  intro Q hQ hQD u
  let W := D ^ 2 * (1 + |Real.log D|) ^ (6 : ℕ)
  have hm := hmass D hD Q hQ hQD
  rw [inv_mul_eq_div] at hm
  have hcost : ENNReal.ofReal (K * invariantMass Q ^ 2 *
      (1 + |Real.log (invariantMass Q / c.mass)|) ^ (3 : ℕ)) ≤ ENNReal.ofReal (K * J * W) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc K, mul_assoc K]
    exact mul_le_mul_of_nonneg_left hm hK
  have h := (hrow Q hQ u i j).trans (mul_le_mul' (mul_le_mul' hcost le_rfl) le_rfl)
  have he : ENNReal.ofReal (K * J * W) * phaseTwo univ * solid univ = C * ENNReal.ofReal W := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK hJ)]
    unfold C
    ac_rfl
  rw [he] at h
  simpa only [N, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- The added mark uses the published weighted kernel itself, in each
of the three marked slots. -/
theorem exists_fixedTotalAddedMark_square_row_uniform (c : Constants) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : CollisionData), A.Rs ≤ 1/2 → ∀ (D : ℝ) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      FixedTotalMarkedSquareRow (fun z => energyNormalizedAddedMark A c z.1 z.2 a i j) D C := by
  obtain ⟨C, hC, hrow⟩ := exists_energyNormalizedAddedMark_square_row_bound c
  refine ⟨C, hC, fun A hA D a i j => ?_⟩
  let K (z : Shell 2 × Shell 3) := energyNormalizedAddedMark A c z.1 z.2 2 i (j ∘ markedOutputPermutation a)
  have hK : Measurable K := measurable_energyNormalizedAddedMark A c 2 i _
  simp_rw [← energyNormalizedAddedMark_output_permute A c _ _ a i j]
  apply FixedTotalMarkedSquareRow.output_permute hK _ (markedOutputPermutation a)
  exact fixedTotalMarkedSquareRow_of_chart hK (fun Q hQ _ u => hrow A hA Q hQ u i _)

theorem exists_fixedTotalAddedMark_square_row (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (D : ℝ) (a : Fin 3) (i : Spins 2) (j : Spins 3),
      FixedTotalMarkedSquareRow (fun z => energyNormalizedAddedMark A c z.1 z.2 a i j) D C := by
  obtain ⟨C,hC,hRow⟩ := exists_fixedTotalAddedMark_square_row_uniform c
  exact ⟨C,hC,hRow A hA⟩

theorem exists_fixedTotalAddedMark_small_square_row (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ b : ℕ, ∀ D ∈ Ioc (0 : ℝ) δ,
      ∀ (a : Fin 3) (i : Spins 2) (j : Spins 3),
        FixedTotalMarkedSquareRow (fun z => energyNormalizedAddedMark A c z.1 z.2 a i j) D
          (C * ENNReal.ofReal (D ^ 2 * (1 + |Real.log D|) ^ (2*b))) := by
  obtain ⟨K, hK, b, hrow⟩ := exists_energyNormalizedAddedMark_exact_square_row_bound c
  obtain ⟨J, hJ, hmass⟩ := exists_markedMassLog_lab_bound c.vertex (vertex_pos c) b
  let C := ENNReal.ofReal (K * J) * phaseTwo univ * solid univ
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top phaseTwo_mass_ne_top) solid_mass_ne_top
  refine ⟨1 / c.vertex, by positivity [vertex_pos c], C, hC, b, ?_⟩
  intro D hD a i j
  let N (z : Shell 2 × Shell 3) := energyNormalizedAddedMark A c z.1 z.2 2 i (j ∘ markedOutputPermutation a)
  have hN : Measurable N := measurable_energyNormalizedAddedMark A c 2 i _
  simp_rw [← energyNormalizedAddedMark_output_permute A c _ _ a i j]
  apply FixedTotalMarkedSquareRow.output_permute hN _ (markedOutputPermutation a)
  apply fixedTotalMarkedSquareRow_of_chart hN
  intro Q hQ hQD u
  let W := D ^ 2 * (1 + |Real.log D|) ^ (2*b)
  have hcost : ENNReal.ofReal (K * invariantMass Q ^ 2 *
      (1 + |Real.log (c.vertex * invariantMass Q)|) ^ b) ≤ ENNReal.ofReal (K * J * W) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc K, mul_assoc K]
    exact mul_le_mul_of_nonneg_left (hmass D hD Q hQ hQD) hK
  have h := (hrow A hA Q hQ u i (j ∘ markedOutputPermutation a)).trans
    (mul_le_mul' (mul_le_mul' hcost le_rfl) le_rfl)
  have he : ENNReal.ofReal (K * J * W) * phaseTwo univ * solid univ = C * ENNReal.ofReal W := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK hJ)]
    unfold C
    ac_rfl
  rwa [he] at h

end QG.Scalar.Scattering
