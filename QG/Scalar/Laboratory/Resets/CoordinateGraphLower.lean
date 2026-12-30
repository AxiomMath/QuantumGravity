import QG.Scalar.Laboratory.Resets.JoinedHermite

/-! Bounded annihilation on the output of the maximal shifted number graph. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private normalizedLower normalizedLower_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

variable {n : ℕ}

private def graphLowerFactor (i : Fin n) (a : Occupation n) : ℝ :=
  Real.sqrt (a i + 1 : ℝ) / powerWeight 1 (a + step i)

private theorem graphLowerFactor_le (i : Fin n) (a : Occupation n) :
    |graphLowerFactor i a| ≤ 1 := by
  have ha : (a i : ℝ) ≤ (level a : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hd : 0 < powerWeight 1 (a + step i) := by simp [powerWeight]; positivity
  have hnon : 0 ≤ graphLowerFactor i a := div_nonneg (Real.sqrt_nonneg _) hd.le
  rw [abs_of_nonneg hnon, graphLowerFactor, div_le_one₀ hd]
  rw [powerWeight, pow_one, level_add_step, Nat.cast_add, Nat.cast_one]
  have hs := Real.sq_sqrt (show 0 ≤ (a i : ℝ) + 1 by positivity)
  nlinarith [Real.sqrt_nonneg ((a i : ℝ) + 1), sq_nonneg (Real.sqrt ((a i : ℝ) + 1) - 1)]

private abbrev graphLowerEntry (i : Fin n) (w : (oscillatorSpace n).E) (a : Occupation n) : ℂ :=
  (graphLowerFactor i a : ℂ) * (cBasis n).repr w (a + step i)

private theorem graphLowerEntry_sum (i : Fin n) (w : (oscillatorSpace n).E)
    (s : Finset (Occupation n)) : ∑ a ∈ s, ‖graphLowerEntry i w a‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  classical
  let z := (cBasis n).repr w
  have hs : Function.Injective (fun a : Occupation n => a + step i) := fun _ _ h => add_right_cancel h
  have hTwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  calc
    _ ≤ ∑ a ∈ s, ‖z (a + step i)‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (graphLowerFactor_le i a)
    _ = ∑ a ∈ s.image (fun a => a + step i), ‖z a‖ ^ 2 :=
      (Finset.sum_image (f := fun a : Occupation n => ‖z a‖ ^ 2)
        (fun _ _ _ _ h => hs h)).symm
    _ ≤ ‖w‖ ^ 2 := by
      have h := (memℓp_gen_iff' hTwo).mp z.property (s.image (fun a => a + step i))
      have hNorm := lp.norm_rpow_eq_tsum (f := z) hTwo
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h hNorm
      rw [← hNorm, show ‖z‖ = ‖w‖ from (cBasis n).repr.norm_map w] at h
      exact h

private def graphLowerSequence (i : Fin n) (w : (oscillatorSpace n).E) :
    lp (fun _ : Occupation n => ℂ) 2 := by
  refine ⟨graphLowerEntry i w, memℓp_gen' (C := ‖w‖ ^ 2) ?_⟩
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact graphLowerEntry_sum i w s

/-- For a vector in the first `1+N` graph, its lowering is obtained by a
contractive map on the graph output. This is the maximal graph extension
of the same normalized Schwartz lowering. -/
def coordinateGraphLower (i : Fin n) : (oscillatorSpace n).E →L[ℂ] (oscillatorSpace n).E :=
  LinearMap.mkContinuous
    { toFun := fun w => (cBasis n).repr.symm (graphLowerSequence i w)
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext a
        change graphLowerEntry i (x+y) a = graphLowerEntry i x a + graphLowerEntry i y a
        simp only [graphLowerEntry, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun z x => by
        rw [← map_smul, RingHom.id_apply]
        congr 1
        ext a
        change graphLowerEntry i (z • x) a = z * graphLowerEntry i x a
        simp only [graphLowerEntry, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        ring }
    1 (fun w => by
      rw [one_mul]
      change ‖(cBasis n).repr.symm (graphLowerSequence i w)‖ ≤ ‖w‖
      rw [(cBasis n).repr.symm.norm_map]
      apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
      intro s
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      exact graphLowerEntry_sum i w s)

/-- The bounded lowering on the graph output has norm at most one. -/
theorem coordinateGraphLower_norm_le (i : Fin n) (w : (oscillatorSpace n).E) :
    ‖coordinateGraphLower i w‖ ≤ ‖w‖ := by
  change ‖(cBasis n).repr.symm (graphLowerSequence i w)‖ ≤ ‖w‖
  rw [(cBasis n).repr.symm.norm_map]
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact graphLowerEntry_sum i w s

/-- The exact descending occupation row on the maximal shifted number graph. -/
theorem coordinateGraphLower_coeff (i : Fin n) (a : Occupation n) {x w : (oscillatorSpace n).E}
    (hw : Graph (numberOp one_pos (coordinateId n) 1) x w) :
    ⟪cBasis n a, coordinateGraphLower i w⟫_ℂ =
      (Real.sqrt (a i + 1 : ℝ) : ℂ) * ⟪cBasis n (a + step i), x⟫_ℂ := by
  rw [← (cBasis n).repr_apply_apply]
  change ((cBasis n).repr ((cBasis n).repr.symm (graphLowerSequence i w))) a = _
  rw [(cBasis n).repr.apply_symm_apply]
  change graphLowerEntry i w a = _
  have h : (cBasis n).repr w (a + step i) = (powerWeight 1 (a + step i) : ℂ) *
      (cBasis n).repr x (a + step i) :=
    (numberOp_graph one_pos (coordinateId n) 1 _ _).mp hw (a + step i)
  rw [graphLowerEntry, h, (cBasis n).repr_apply_apply x, graphLowerFactor, Complex.ofReal_div]
  have hD : (powerWeight 1 (a + step i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by simp [powerWeight]; positivity)
  field_simp

/-- The graph lowering agrees with the normalized coordinate derivative on
all Schwartz representatives. -/
theorem coordinateGraphLower_eq_schwartz (i : Fin n) (f : SchwartzMap (Coord n) ℂ)
    {w : (oscillatorSpace n).E} (hw : Graph (numberOp one_pos (coordinateId n) 1) (coordL2 f) w) :
    coordinateGraphLower i w = normalizedLower i f := by
  apply (cBasis n).repr.injective
  ext a
  rw [(cBasis n).repr_apply_apply, (cBasis n).repr_apply_apply,
    coordinateGraphLower_coeff i a hw, normalizedLower_coeff]

end QG.Scalar.Laboratory
