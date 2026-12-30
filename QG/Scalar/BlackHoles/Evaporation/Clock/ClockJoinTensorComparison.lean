import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTensorCapture

/-! Applied telescoping on the entire ordered and symmetric count
sectors. The comparison retains the expected one-leg error. -/

noncomputable section

open QG.ScalarModel QG.Witness QG.Recognition
open QG.Scalar.Binding.PressureHardExterior QG.Scalar.Binding.PressureSymmetricCounts
open QG.Scalar.Records (swapLegs split_commute)
open scoped InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinTensorComparison

open private pull_left_mono pull_left_nonneg from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

variable {H K L : Hilbert}

private abbrev square (A : Op H) : Op H := star A * A

private theorem square_diag (A : Op H) (v : H.E) :
    (⟪v, square A v⟫_ℂ).re = ‖A v‖ ^ 2 := by
  rw [square, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem diag_mono {A B : Op H} (h : A ≤ B) (v : H.E) :
    (⟪v, A v⟫_ℂ).re ≤ (⟪v, B v⟫_ℂ).re := by
  have hPos := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr h)
  have hP := hPos.re_inner_nonneg_right v
  change 0 ≤ (⟪v, B v - A v⟫_ℂ).re at hP
  rwa [inner_sub_right, Complex.sub_re, sub_nonneg] at hP

private theorem diag_smul (r : ℝ) (u v : H.E) :
    (⟪u, r • v⟫_ℂ).re = r * (⟪u, v⟫_ℂ).re := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  change ((r : ℂ) * ⟪u, v⟫_ℂ).re = _
  simp [Complex.mul_re]

private theorem square_le_one {A : Op H} (hA : ‖A‖ ≤ 1) : square A ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg A)).mp
  rw [CStarRing.norm_star_mul_self]
  simpa only [pow_two] using (pow_le_one₀ (norm_nonneg _) hA (n := 2))

private theorem tensor_square (S : Split H K L) (A : Op H) (B : Op K) :
    square (tensorOperator S A B) = tensorOperator S (square A) (square B) := by
  have ha : star (tensorOperator S A B) = tensorOperator S (star A) (star B) := by
    simp only [tensorOperator, star_mul, ContinuousLinearMap.star_eq_adjoint, ← pullAdjoint]
    exact (split_commute S A.adjoint B.adjoint).eq.symm
  rw [square, ha]
  apply onTotal (pairTotal S)
  rintro ⟨x, y⟩
  simp only [mul_apply_eq_comp, tensorOperator_pair, square]

variable (T : TensorModel H)

private theorem tensorPower_square_le_one {A : Op H} (hA : ‖A‖ ≤ 1) (n : ℕ) :
    square (tensorPower T A n) ≤ 1 := by
  induction n with
  | zero => simp [tensorPower, square]
  | succ n ih =>
    rw [tensorPower, tensor_square]
    have h := tensorOperator_mono (T.split n) zero_le_one
      (star_mul_self_nonneg (tensorPower T A n)) (square_le_one hA) ih
    simpa only [tensorOperator, (T.split n).left.total, (T.split n).right.total, one_mul] using h

private theorem tensorGenerator_nonneg {D : Op H} (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ tensorGenerator T D n := by
  induction n with
  | zero => simp [tensorGenerator]
  | succ n ih =>
    exact add_nonneg (pull_left_nonneg (T.split n) hD)
      (pull_left_nonneg (swapLegs (T.split n)) ih)

private theorem sqrt_weighted_add_sq (n : ℕ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (Real.sqrt p + Real.sqrt ((n : ℝ) * q)) ^ 2 ≤ ((n : ℝ) + 1) * (p + q) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  have he :
      (Real.sqrt p + Real.sqrt (n : ℝ) * Real.sqrt q) ^ 2 +
        (Real.sqrt (n : ℝ) * Real.sqrt p - Real.sqrt q) ^ 2 =
      ((Real.sqrt (n : ℝ)) ^ 2 + 1) * ((Real.sqrt p) ^ 2 + (Real.sqrt q) ^ 2) := by ring
  rw [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt hp, Real.sq_sqrt hq] at he
  linarith only [he, sq_nonneg (Real.sqrt (n : ℝ) * Real.sqrt p - Real.sqrt q)]

/-- The squared difference of two contraction products is bounded by
the number of legs times the sum of the one-leg squared errors.
The operator order gives the estimate for coherent count sectors
and allows the original spectator factors. -/
theorem tensorPower_square_difference_le {A B : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (n : ℕ) :
    square (tensorPower T A n - tensorPower T B n) ≤
      (n : ℝ) • tensorGenerator T (square (A - B)) n := by
  induction n with
  | zero => simp [tensorPower, tensorGenerator, square]
  | succ n ih =>
    let S := T.split n
    let A₀ := tensorPower T A n
    let B₀ := tensorPower T B n
    let D := square (A - B)
    let G := tensorGenerator T D n
    let F := tensorOperator S (A - B) A₀
    let E := tensorOperator S B (A₀ - B₀)
    have hG : 0 ≤ G := tensorGenerator_nonneg T (star_mul_self_nonneg _) n
    have hF : square F ≤ S.left.pull D := by
      dsimp only [F]
      rw [tensor_square]
      have h := tensorOperator_mono S (star_mul_self_nonneg (A - B))
        (star_mul_self_nonneg A₀) (le_refl D) (tensorPower_square_le_one T hA n)
      simpa only [tensorOperator, S.right.total, mul_one] using h
    have hE : square E ≤ (n : ℝ) • S.right.pull G := by
      dsimp only [E]
      rw [tensor_square]
      have h := tensorOperator_mono S zero_le_one (star_mul_self_nonneg (A₀ - B₀))
        (square_le_one hB) ih
      simpa only [tensorOperator, S.left.total, one_mul,
        ContinuousLinearMap.map_smul_of_tower] using h
    have hSum : tensorPower T A (n + 1) - tensorPower T B (n + 1) = F + E := by
      change tensorOperator S A A₀ - tensorOperator S B B₀ =
        tensorOperator S (A - B) A₀ + tensorOperator S B (A₀ - B₀)
      simp only [tensorOperator, map_sub, mul_sub, sub_mul]
      abel
    let M := (↑(n + 1) : ℝ) • tensorGenerator T (square (A - B)) (n + 1)
    let N := square (tensorPower T A (n + 1) - tensorPower T B (n + 1))
    change N ≤ M
    have hM : 0 ≤ M := smul_nonneg (Nat.cast_nonneg _) (tensorGenerator_nonneg T
      (star_mul_self_nonneg (A - B)) (n + 1))
    have hN : 0 ≤ N := star_mul_self_nonneg _
    have hS : IsSelfAdjoint (M - N) :=
      (IsSelfAdjoint.of_nonneg hM).sub (IsSelfAdjoint.of_nonneg hN)
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
    refine ⟨hS, fun v => ?_⟩
    let p := (⟪v, S.left.pull D v⟫_ℂ).re
    let q := (⟪v, S.right.pull G v⟫_ℂ).re
    have hp : 0 ≤ p := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (pull_left_nonneg S (star_mul_self_nonneg (A - B)))).re_inner_nonneg_right v
    have hq : 0 ≤ q := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (pull_left_nonneg (swapLegs S) hG)).re_inner_nonneg_right v
    have hfv : ‖F v‖ ^ 2 ≤ p := by
      rw [← square_diag]
      exact diag_mono hF v
    have hev : ‖E v‖ ^ 2 ≤ (n : ℝ) * q := by
      have h := diag_mono hE v
      rw [square_diag, smul_apply, diag_smul] at h
      exact h
    have he : ‖(F + E) v‖ ^ 2 ≤ ((n : ℝ) + 1) * (p + q) := by
      rw [add_apply]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
        (add_le_add (Real.le_sqrt_of_sq_le hfv) (Real.le_sqrt_of_sq_le hev))) 2).trans ?_
      exact sqrt_weighted_add_sq n hp hq
    have hRe : 0 ≤ (⟪v, (M - N) v⟫_ℂ).re := by
      dsimp only [M, N]
      rw [sub_apply, inner_sub_right, Complex.sub_re, square_diag, hSum,
        sub_nonneg, smul_apply, diag_smul, tensorGenerator]
      change ‖(F + E) v‖ ^ 2 ≤ (↑(n + 1) : ℝ) *
        (⟪v, S.left.pull D v + S.right.pull G v⟫_ℂ).re
      rw [inner_add_right, Complex.add_re, Nat.cast_succ]
      exact he
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [show ⟪(M - N) v, v⟫_ℂ = ⟪v, (M - N) v⟫_ℂ from hS.isSymmetric v v]
      exact hRe
    · exact (hS.isSymmetric.im_inner_apply_self v).symm

theorem tensorPower_difference_sq_le {A B : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {n : ℕ} (v : (T.carrier n).E) :
    ‖tensorPower T A n v - tensorPower T B n v‖ ^ 2 ≤
      (n : ℝ) * (⟪v, tensorGenerator T (square (A - B)) n v⟫_ℂ).re := by
  have h := diag_mono (tensorPower_square_difference_le T hA hB n) v
  rw [square_diag, sub_apply, smul_apply,
    diag_smul] at h
  exact h


/-- The same applied estimate on the complete symmetric sector. -/
theorem symmetric_difference_sq_le {A B : Op H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {n : ℕ} (v : (symmetricHilbert T n).E) :
    ‖onSymmetric T n (tensorPower T A n) v - onSymmetric T n (tensorPower T B n) v‖ ^ 2 ≤
      (n : ℝ) * (⟪symmetricInclusion T n v,
        tensorGenerator T (square (A - B)) n (symmetricInclusion T n v)⟫_ℂ).re := by
  rw [← (symmetricInclusion T n).norm_map, map_sub,
    onSymmetric_intertwines T n _ (fun _ hv => tensorPower_preserves_symmetric T A hv),
    onSymmetric_intertwines T n _ (fun _ hv => tensorPower_preserves_symmetric T B hv)]
  exact tensorPower_difference_sq_le T hA hB _

end QG.Scalar.Evaporation.ClockJoinTensorComparison
