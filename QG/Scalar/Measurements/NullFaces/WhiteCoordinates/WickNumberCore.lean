import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberLowering

/-! Dimension-uniform Hilbert--Schmidt estimates for the three Wick parts. -/

noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

/-- Entries of a kernel on the ordered pairs of retained real modes. -/
abbrev WickKernel (n : ℕ) := Fin n × Fin n → ℂ

/-- Squared Hilbert--Schmidt norm for counting measure on the two mode indices. -/
def wickKernelSq (K : WickKernel n) : ℝ := ∑ ij, ‖K ij‖ ^ 2

private theorem wickKernelSq_nonneg (K : WickKernel n) : 0 ≤ wickKernelSq K :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_kernel_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (K : ι → ℂ) (v : ι → E) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∑ i, ‖v i‖ ^ 2 ≤ B ^ 2) :
    ‖∑ i, K i • v i‖ ≤ Real.sqrt (∑ i, ‖K i‖ ^ 2) * B := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
    (mul_le_mul_of_nonneg_left hv (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem norm_of_core_pairing (z : CorePoly n) {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ q, ‖⟪core hh U q, core hh U z⟫_ℂ‖ ≤ B * ‖core hh U q‖) :
    ‖core hh U z‖ ≤ B := by
  have h := hz z
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h
  change ‖((‖core hh U z‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at h
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), pow_two] at h
  rcases (norm_nonneg (core hh U z)).eq_or_lt with hn | hn
  · rwa [← hn]
  · exact le_of_mul_le_mul_right h hn

/-- Two annihilators in normal order. -/
def wickDown (hbar : ℝ) (K : WickKernel n) : Module.End ℂ (CorePoly n) :=
  ∑ ij, K ij • (annihilate hbar ij.2 * annihilate hbar ij.1)

/-- The mixed part in normal order, counted once. -/
def wickMixed (hbar : ℝ) (K : WickKernel n) : Module.End ℂ (CorePoly n) :=
  ∑ ij, K ij • (create hbar ij.1 * annihilate hbar ij.2)

/-- Two creators in normal order. -/
def wickUp (hbar : ℝ) (K : WickKernel n) : Module.End ℂ (CorePoly n) :=
  ∑ ij, K ij • (create hbar ij.1 * create hbar ij.2)

/-- The normal-ordered Wick quadratic for a symmetric kernel. -/
def wickQuadratic (hbar : ℝ) (K : WickKernel n) : Module.End ℂ (CorePoly n) :=
  (wickUp hbar K + (2 : ℂ) • wickMixed hbar K) + wickDown hbar K

local notation "W" => weight hh U (powerWeight 1)

theorem wickDown_bound (K : WickKernel n) (p : CorePoly n) :
    ‖core hh U (wickDown hbar K p)‖ ≤ Real.sqrt (wickKernelSq K) * ‖core hh U (W p)‖ := by
  simp only [wickDown, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  apply norm_kernel_sum K _ (norm_nonneg _)
  refine (wick_double_lowering_sq hh U p).trans ?_
  apply pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply weight_norm_le
  intro m
  rw [abs_of_nonneg (Nat.cast_nonneg _), powerWeight, pow_one]
  linarith

private def mixedWeight (d : ℕ) : ℝ := Real.sqrt (2 + (d : ℝ))

private theorem mixed_sq_bound (p : CorePoly n) :
    (∑ i, ‖core hh U (weight hh U (fun m => mixedWeight (level m))
        (annihilate hbar i p))‖ ^ 2) ≤ ‖core hh U (W p)‖ ^ 2 := by
  rw [wick_weighted_lowering_sq, weight_form, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mixedWeight, Real.sq_sqrt (by positivity), powerWeight, pow_one]
  cases h : level m with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]

private theorem mixed_inv_sq_bound (q : CorePoly n) :
    (∑ i, ‖core hh U (weight hh U (fun m => (mixedWeight (level m))⁻¹)
        (annihilate hbar i q))‖ ^ 2) ≤ ‖core hh U q‖ ^ 2 := by
  rw [wick_weighted_lowering_sq hh U (fun d => (mixedWeight d)⁻¹), weight_form]
  have hq : core hh U q = core hh U (weight hh U (fun _ => 1) q) := by rw [weight_one]; rfl
  conv_rhs => rw [hq, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [inv_pow, mixedWeight, Real.sq_sqrt (by positivity), one_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), one_mul]
  cases h : level m with
  | zero => simp
  | succ d => simp only [Nat.succ_sub_one, Nat.cast_succ]; linarith

private theorem mixed_insert (p q : CorePoly n) (i j : Fin n) :
    ⟪core hh U (annihilate hbar i q), core hh U (annihilate hbar j p)⟫_ℂ =
      ⟪core hh U (weight hh U (fun m => (mixedWeight (level m))⁻¹) (annihilate hbar i q)),
        core hh U (weight hh U (fun m => mixedWeight (level m)) (annihilate hbar j p))⟫_ℂ := by
  rw [wick_weight_inner hh U, ← Module.End.mul_apply, ← weight_mul]
  have h (m : Occupation n) : (mixedWeight (level m))⁻¹ * mixedWeight (level m) = 1 :=
    inv_mul_cancel₀ ((Real.sqrt_pos.mpr (by positivity : 0 < 2 + (level m : ℝ))).ne')
  simp only [h, weight_one, Module.End.one_apply]

theorem wickMixed_bound (K : WickKernel n) (p : CorePoly n) :
    ‖core hh U (wickMixed hbar K p)‖ ≤ Real.sqrt (wickKernelSq K) * ‖core hh U (W p)‖ := by
  apply norm_of_core_pairing hh U _ (by positivity)
  intro q
  let l (i : Fin n) := core hh U (weight hh U (fun m => (mixedWeight (level m))⁻¹)
    (annihilate hbar i q))
  let r (j : Fin n) := core hh U (weight hh U (fun m => mixedWeight (level m))
    (annihilate hbar j p))
  simp only [wickMixed, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, ← core_annihilate_inner,
    mixed_insert hh U]
  change ‖∑ ij, K ij * ⟪l ij.1, r ij.2⟫_ℂ‖ ≤ _
  rw [mul_right_comm, mul_assoc]
  apply norm_kernel_sum K (fun ij => ⟪l ij.1, r ij.2⟫_ℂ) (by positivity)
  calc
    _ ≤ ∑ ij : Fin n × Fin n, ‖l ij.1‖ ^ 2 * ‖r ij.2‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro ij _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = (∑ i, ‖l i‖ ^ 2) * (∑ j, ‖r j‖ ^ 2) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul (mixed_inv_sq_bound hh U q) (mixed_sq_bound hh U p)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem weight_create_shift (f : ℕ → ℝ) (i : Fin n) :
    weight hh U (fun m => f (level m)) * create hbar i =
      create hbar i * weight hh U (fun m => f (level m + 1)) := by
  apply (polyBasis hh U).ext
  intro m
  simp only [polyBasis_apply, Module.End.mul_apply, unitPoly_create hh U,
    weight_unitPoly, map_smul, level_add_step]
  exact smul_comm _ _ _

private theorem weight_wickUp_shift (f : ℕ → ℝ) (K : WickKernel n) (p : CorePoly n) :
    weight hh U (fun m => f (level m)) (wickUp hbar K p) =
      wickUp hbar K (weight hh U (fun m => f (level m + 1 + 1)) p) := by
  have he (g : ℕ → ℝ) (i : Fin n) (q : CorePoly n) :
      weight hh U (fun m => g (level m)) (create hbar i q) =
        create hbar i (weight hh U (fun m => g (level m + 1)) q) :=
    LinearMap.congr_fun (weight_create_shift hh U g i) q
  simp only [wickUp, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [he f ij.1 (create hbar ij.2 p), he (fun d => f (d + 1)) ij.2 p]

private theorem wickUp_test (K : WickKernel n) (p q : CorePoly n) :
    ⟪core hh U q, core hh U (wickUp hbar K p)⟫_ℂ =
      ∑ ij, K ij * ⟪core hh U (annihilate hbar ij.2 (annihilate hbar ij.1 q)), core hh U p⟫_ℂ := by
  simp only [wickUp, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, ← core_annihilate_inner]

set_option maxHeartbeats 800000 in
theorem wickUp_bound (K : WickKernel n) (p : CorePoly n) :
    ‖core hh U (wickUp hbar K p)‖ ≤ 3 * Real.sqrt (wickKernelSq K) * ‖core hh U (W p)‖ := by
  apply norm_of_core_pairing hh U _ (by positivity)
  intro q
  let q' := weight hh U (fun m => (powerWeight 1 m)⁻¹) q
  let p' := weight hh U (fun m => 3 + (level m : ℝ)) p
  have he : W q' = q := by
    change (W * weight hh U (fun m => (powerWeight 1 m)⁻¹)) q = q
    rw [← weight_mul]
    simp only [mul_inv_cancel₀ (powerWeight_pos _ _).ne', weight_one, Module.End.one_apply]
  have hpair :
      ⟪core hh U q, core hh U (wickUp hbar K p)⟫_ℂ =
        ⟪core hh U q', core hh U (wickUp hbar K p')⟫_ℂ := by
    have hlabel : (fun m : Occupation n => (1 + ((level m + 1 + 1 : ℕ) : ℝ)) ^ (1 : ℕ)) =
        (fun m => 3 + (level m : ℝ)) := by
      funext m
      push_cast
      ring
    have hshift : W (wickUp hbar K p) = wickUp hbar K p' := by
      have h := weight_wickUp_shift hh U (fun d => (1 + (d : ℝ)) ^ (1 : ℕ)) K p
      rw [hlabel] at h
      exact h
    rw [← hshift, ← wick_weight_inner hh U, he]
  have hq : ‖core hh U (weight hh U (fun m => level m) q')‖ ≤ ‖core hh U q‖ := by
    change ‖core hh U ((weight hh U (fun m => (level m : ℝ)) *
      weight hh U (fun m => (powerWeight 1 m)⁻¹)) q)‖ ≤ ‖core hh U q‖
    rw [← weight_mul]
    have eq_one : core hh U q = core hh U (weight hh U (fun _ => 1) q) := by
      rw [weight_one]
      rfl
    conv_rhs => rw [eq_one]
    apply weight_norm_le
    intro m
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr (powerWeight_pos 1 m).le)),
      ← div_eq_mul_inv, div_le_iff₀ (powerWeight_pos _ _),
      one_mul, powerWeight, pow_one]
    linarith
  have hp : ‖core hh U p'‖ ≤ 3 * ‖core hh U (W p)‖ := by
    have h := weight_norm_scaled_le hh U (s := 1) (t := 3) (b := powerWeight 1)
      (a := fun m => 3 + (level m : ℝ)) (by norm_num) (fun m => by
        rw [one_mul, abs_of_nonneg (by positivity), powerWeight, pow_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) (level m)]) p
    simpa only [abs_one, one_mul] using h
  rw [hpair, wickUp_test hh U]
  calc
    _ ≤ Real.sqrt (wickKernelSq K) * (‖core hh U q‖ * ‖core hh U p'‖) := by
      apply norm_kernel_sum K _ (by positivity)
      calc
        _ ≤ ∑ ij : Fin n × Fin n,
            ‖core hh U (annihilate hbar ij.2 (annihilate hbar ij.1 q'))‖ ^ 2 *
              ‖core hh U p'‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro ij _
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ ≤ _ := by
          rw [← Finset.sum_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right ((wick_double_lowering_sq hh U q').trans
            (pow_le_pow_left₀ (norm_nonneg _) hq 2)) (sq_nonneg _)
    _ ≤ _ := by
      calc
        _ ≤ Real.sqrt (wickKernelSq K) * (‖core hh U q‖ * (3 * ‖core hh U (W p)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (by positivity)
        _ = _ := by ring

theorem wickQuadratic_core_bound (K : WickKernel n) (p : CorePoly n) :
    ‖core hh U (wickQuadratic hbar K p)‖ ≤ 6 * Real.sqrt (wickKernelSq K) * ‖core hh U (W p)‖ := by
  simp only [wickQuadratic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  calc
    _ ≤ (‖core hh U (wickUp hbar K p)‖ + 2 * ‖core hh U (wickMixed hbar K p)‖) +
        ‖core hh U (wickDown hbar K p)‖ := by
      calc
        _ ≤ ‖core hh U (wickUp hbar K p) + (2 : ℂ) • core hh U (wickMixed hbar K p)‖ +
            ‖core hh U (wickDown hbar K p)‖ := norm_add_le _ _
        _ ≤ _ := by
          gcongr
          simpa only [norm_smul, Complex.norm_ofNat] using
            norm_add_le (core hh U (wickUp hbar K p)) ((2 : ℂ) • core hh U (wickMixed hbar K p))
    _ ≤ _ := by
      linarith [wickUp_bound hh U K p, wickMixed_bound hh U K p, wickDown_bound hh U K p]

end QG.Scalar.Laboratory
