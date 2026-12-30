import QG.Scalar.Laboratory.Communication.WorkingSpace.CentredFollows

/-! Normalize an approximate state without leaving the zero occupation column. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

set_option autoImplicit false

private def idleOfFiniteColumnMass {H : Hilbert} (u : ℕ → H.E)
    (hu : (∑' i, ENNReal.ofReal (‖u i‖ ^ 2)) ≠ ∞) : Idle H ℕ :=
  ⟨u, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
    ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hu)⟩

private theorem idle_column_square_hasSum {H : Hilbert} (u : Idle H ℕ) :
    HasSum (fun i => ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  have hTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (memℓp_gen_iff hTwo).mp u.property
  have hn := lp.norm_rpow_eq_tsum hTwo u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs hn
  rw [hn]
  exact hs.hasSum

private theorem idle_column_mass {H : Hilbert} (u : Idle H ℕ) :
    (∑' i, ENNReal.ofReal (‖u i‖ ^ 2)) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hs := idle_column_square_hasSum u
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

/-- If the transported columns are within squared error `B < 1` of a
normalized list, radial normalization in the zero occupation column costs
at most that same squared error. -/
theorem normalizeWorking_columns {c : Constants} {x : Realized c} {ι : Type}
    (D : Columns x.H (ι → ℕ)) (u : ℕ → x.H.E)
    (hu : ∀ i, u i ∈ Set.range (D.V 0))
    (hMass : (∑' i, ENNReal.ofReal (‖u i‖ ^ 2)) ≤ 1)
    (x₀ : ℕ → x.H.E) (hx₀ : (∑' i, ENNReal.ofReal (‖x₀ i‖ ^ 2)) = 1)
    (U : Unitary x.H x.H) {B : ℝ} (hB : 0 ≤ B) (hB₁ : B < 1)
    (hError : centreColumnError x₀ (fun i => U (u i)) ≤ ENNReal.ofReal B) :
    ∃ σ : State x.H, (∀ i, σ.vec i ∈ Set.range (D.V 0)) ∧
      centreColumnError u σ.vec ≤ ENNReal.ofReal B := by
  let v (i : ℕ) := U.symm (x₀ i)
  have hvMass : (∑' i, ENNReal.ofReal (‖v i‖ ^ 2)) = 1 := by
    simpa only [v, U.symm.norm_map] using hx₀
  have hvError : centreColumnError v u = centreColumnError x₀ (fun i => U (u i)) := by
    unfold centreColumnError
    apply tsum_congr
    intro i
    rw [← U.norm_map (v i - u i), map_sub, show U (v i) = x₀ i from U.apply_symm_apply _]
  let p := idleOfFiniteColumnMass u (ne_top_of_le_ne_top ENNReal.one_ne_top hMass)
  let q := idleOfFiniteColumnMass v (by rw [hvMass]; exact ENNReal.one_ne_top)
  have hqSq : ‖q‖ ^ 2 = 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one).mp
    rw [← idle_column_mass, ENNReal.ofReal_one]
    exact hvMass
  have hq : ‖q‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hqSq)
  have hpSq : ‖p‖ ^ 2 ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    rw [← idle_column_mass, ENNReal.ofReal_one]
    exact hMass
  have hp : ‖p‖ ≤ 1 := by nlinarith only [hpSq, sq_nonneg (‖p‖ - 1)]
  have hDist : ‖q - p‖ ^ 2 ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [← idle_column_mass (q - p)]
    change centreColumnError v u ≤ ENNReal.ofReal B
    exact hvError.trans_le hError
  have hpPos : 0 < ‖p‖ := by
    by_contra! h
    have hpZero := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [hpZero, sub_zero, hq, one_pow] at hDist
    exact (not_lt_of_ge hDist) hB₁
  let r : Idle x.H ℕ := ‖p‖⁻¹ • p
  have hr : ‖r‖ = 1 := by
    change ‖(‖p‖⁻¹ • p : Idle x.H ℕ)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpPos.le), inv_mul_cancel₀ hpPos.ne']
  let σ : State x.H :=
    ⟨fun i => r i, by simpa only [hr, one_pow] using idle_column_square_hasSum r⟩
  refine ⟨σ, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := hu i
    refine ⟨‖p‖⁻¹ • z, ?_⟩
    change D.V 0 (‖p‖⁻¹ • z) = ‖p‖⁻¹ • u i
    simp only [← Complex.coe_smul, map_smul, hz]
  · have hRadial : ‖p - r‖ = 1 - ‖p‖ := by
      have he : p - r = (1 - ‖p‖⁻¹) • p := by rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs]
      calc
        |1 - ‖p‖⁻¹| * ‖p‖ = |(1 - ‖p‖⁻¹) * ‖p‖| := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg p)]
        _ = 1 - ‖p‖ := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ hpPos.ne', abs_of_nonpos (sub_nonpos.mpr hp),
            neg_sub]
    have hClose : ‖p - r‖ ≤ ‖q - p‖ := by
      rw [hRadial, ← hq]
      exact norm_sub_norm_le q p
    change (∑' i, ENNReal.ofReal (‖(p - r) i‖ ^ 2)) ≤ ENNReal.ofReal B
    rw [idle_column_mass]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hClose 2).trans hDist)

end QG.Scalar.Measurements.Laboratory
