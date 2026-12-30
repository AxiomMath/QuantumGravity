import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow

/-! Retain the original marked row's quadratic mass factor before the lift. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

open private energyNormalizedOriginalMark_sq_le from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow

/-- The energy-normalized squared kernel has a finite row constant, uniform over all
boosts and positive common masses. -/
theorem exists_energyNormalized_originalMark_exact_square_row_bound (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ u : Angle, ∀ i j : Axis,
      (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
        ENNReal.ofReal (legMeasure k *
          (energyNormalizedOriginalMark A c (boostedRestPair P u)
            (markedTripleAtTotal P k n) i j)^2) ∂phaseTwo) ≤ ENNReal.ofReal (C * (invariantMass P)^2 *
          (1 + |Real.log (invariantMass P / c.mass)|)^3) * phaseTwo univ * solid univ := by
  have hc : Continuous (fun t => |A.ceiling t|) := ((A.windows.1 0).2.continuous).abs
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := (1/2 : ℝ))).image hc).bddAbove
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩)
  let N := (2 * Real.pi)^3 * 2
  let C := 64 * (M * c.vertex^3 / Real.sqrt 3)^2 / N
  refine ⟨C, by unfold C N; positivity, ?_⟩
  intro P hP u i j
  let m := invariantMass P
  let t := m / c.mass
  let p := boostedRestPair P u
  let q := markedTripleAtTotal P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hp : total p = P := total_boostedRestPair P hP u
  have hpt : ‖(total p).2‖ < (total p).1 := hp ▸ hP
  have ht₀ : 0 < t := div_pos hm (planck_pos c)
  by_cases ht : t < 1/2
  · let W := 32 / m^4
    have hW : 0 ≤ W := by unfold W; positivity
    have hrow := lintegral_originalMark_at_total_uniform A c hA p hP hp ⟨ht₀, ht⟩ i j
    let B := |A.ceiling t| * ((c.vertex * m)^2 * (1 + |Real.log t|) / 2) *
      (2 * c.vertex * m) / Real.sqrt 3
    calc
      _ ≤ ∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
          ENNReal.ofReal W * ENNReal.ofReal (legMeasure k *
            (originalMark A c p (q k n) 2 i j)^2) ∂phaseTwo := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_threeBodySoftDomain P)] with k hk
        apply lintegral_mono
        intro n
        have hq : total (q k n) = P := by
          change total (![boostedRestPair (P - nullVec k) n 0,
            boostedRestPair (P - nullVec k) n 1, k] : Shell 3) = P
          rw [total, Fin.sum_univ_three]
          change nullVec (boostedRestPair (P - nullVec k) n 0) +
            nullVec (boostedRestPair (P - nullVec k) n 1) + nullVec k = P
          rw [← show
            total (boostedRestPair (P - nullVec k) n) =
              nullVec (boostedRestPair (P - nullVec k) n 0) +
                nullVec (boostedRestPair (P - nullVec k) n 1) by rw [total, Fin.sum_univ_two]]
          rw [total_boostedRestPair _ hk n, sub_add_cancel]
        have h := energyNormalizedOriginalMark_sq_le A c hpt (hp.trans hq.symm) i j
        rw [hp] at h
        change ENNReal.ofReal (legMeasure k * (energyNormalizedOriginalMark A c p (q k n) i j)^2) ≤
          ENNReal.ofReal W * ENNReal.ofReal (legMeasure k * (originalMark A c p (q k n) 2 i j)^2)
        rw [← ENNReal.ofReal_mul hW, mul_left_comm W]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left h (by unfold legMeasure; positivity)
      _ ≤ ENNReal.ofReal W * ((ENNReal.ofReal (B^2) * phaseTwo univ) *
            (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2)))) := by
        simp_rw [lintegral_const_mul' (ENNReal.ofReal W) _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left hrow (by positivity)
      _ ≤ ENNReal.ofReal (C * m^2 * (1+|Real.log t|)^3) * phaseTwo univ * solid univ := by
        have he : ENNReal.ofReal W * ((ENNReal.ofReal (B^2) * phaseTwo univ) *
            (solid univ * ENNReal.ofReal ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2)))) =
            ENNReal.ofReal (W * B^2 * ((2 * |Real.log t|) / ((2 * Real.pi)^3 * 2))) *
            phaseTwo univ * solid univ := by
          rw [ENNReal.ofReal_mul (mul_nonneg hW (sq_nonneg _)), ENNReal.ofReal_mul hW]
          ac_rfl
        rw [he]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply ENNReal.ofReal_le_ofReal
        have hA' : |A.ceiling t| ≤ M := hM ⟨t, ⟨ht₀.le, ht.le⟩, rfl⟩
        have hB : 0 ≤ B := by unfold B; positivity [vertex_pos c, hm]
        let B' := M * ((c.vertex*m)^2 * (1+|Real.log t|)/2) *
          (2*c.vertex*m) / Real.sqrt 3
        have hB' : B ≤ B' := by
          unfold B B'
          gcongr
          positivity [vertex_pos c, hm]
        calc
          _ ≤ W * B'^2 * ((2 * |Real.log t|) / N) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hB' _) hW) (by positivity)
          _ = C * m^2 * ((1+|Real.log t|)^2 * |Real.log t|) := by
            unfold W B' C
            field_simp [hm.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
            ring
          _ ≤ _ := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith : |Real.log t| ≤ 1+|Real.log t|) (sq_nonneg _))
              (by unfold C; dsimp only [N]; positivity)
  · have hz (k : Space3) (n : Angle) :
        originalMark A c p (q k n) 2 i j = 0 := by
      unfold originalMark
      dsimp only
      rw [hp, show A.ceiling (invariantMass P / c.mass) = 0
        from A.windows.2.2.1 t (le_of_not_gt ht)]
      simp only [zero_mul, zero_div]
    change (∫⁻ k in threeBodySoftDomain P, ∫⁻ n : Angle,
      ENNReal.ofReal (legMeasure k * (energyNormalizedOriginalMark A c p (q k n) i j)^2)
        ∂phaseTwo) ≤ _
    simp [energyNormalizedOriginalMark, hz]


end QG.Scalar.Scattering
