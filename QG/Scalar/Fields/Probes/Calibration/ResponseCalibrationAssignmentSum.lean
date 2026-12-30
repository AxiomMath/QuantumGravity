import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSupport

/-! Finite summation in the original annular assignment table. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Fields

private def assignmentCoordinates {j : ℕ} (σ : Equiv.Perm (Fin 3)) :
    Assignment j ≃ Index j × Index j × Index j × Index j × Index j where
  toFun B := (B.1, B.2.1, B.2.2 (σ 0), B.2.2 (σ 1), B.2.2 (σ 2))
  invFun z := (z.1, z.2.1, fun i => (![z.2.2.1, z.2.2.2.1, z.2.2.2.2] : Fin 3 → Index j) (σ.symm i))
  left_inv B := by
    rcases B with ⟨s,t,B⟩
    change (s, t, fun i => (![B (σ 0), B (σ 1), B (σ 2)] : Fin 3 → Index j) (σ.symm i)) = (s,t,B)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    change (![B (σ 0), B (σ 1), B (σ 2)] : Fin 3 → Index j) (σ.symm (σ i)) = B (σ i)
    rw [σ.symm_apply_apply]
    fin_cases i <;> rfl
  right_inv z := by
    rcases z with ⟨s,t,a,b,u⟩
    let F : Fin 3 → Index j := ![a,b,u]
    change (s, t, F (σ.symm (σ 0)), F (σ.symm (σ 1)), F (σ.symm (σ 2))) = _
    simp only [σ.symm_apply_apply]
    rfl

private theorem assignment_product_sum {j : ℕ} (σ : Equiv.Perm (Fin 3))
    (x y a b u : Index j → ℝ) :
    ∑ B : Assignment j, ((1 + radius B.1 + radius B.2.1) * x B.1 * y B.2.1) *
      a (B.2.2 (σ 0)) * b (B.2.2 (σ 1)) * u (B.2.2 (σ 2)) =
      ((∑ s, x s) * (∑ t, y t) + (∑ s, radius s * x s) * (∑ t, y t) +
        (∑ s, x s) * (∑ t, radius t * y t)) *
        (∑ i, a i) * (∑ l, b l) * (∑ k, u k) := by
  let f (z : Index j × Index j × Index j × Index j × Index j) :=
    ((1 + radius z.1 + radius z.2.1) * x z.1 * y z.2.1) * a z.2.2.1 * b z.2.2.2.1 * u z.2.2.2.2
  change (∑ B : Assignment j, f (assignmentCoordinates σ B)) = _
  rw [Equiv.sum_comp (assignmentCoordinates σ) f]
  simp only [Fintype.sum_prod_type, f, ← Finset.mul_sum, ← Finset.sum_mul]
  have h (s t : Index j) :
      (1 + radius s + radius t) * x s * y t =
        x s * y t + (radius s * x s) * y t + x s * (radius t * y t) := by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Write the two-pair price as nonnegative independent sums on each
slot, overcounting each assignment by all valid choices of its ordered
anchor pair. The factor six counts permutations of the three slots. -/
theorem responseCalibration_assignment_main_sum {j : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (A : Finset (Assignment j)) (σ : Assignment j → Equiv.Perm (Fin 3))
    (hσ : ∀ B ∈ A,
      responseCalibrationRingIndex (B.2.2 (σ B 0)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (B.2.2 (σ B 1)) ∈ responseCalibrationAnchorRings ∧
      responseCalibrationRingIndex (B.2.2 (σ B 2)) ∈ responseCalibrationThirdRings j)
    (n : Index j → ℕ) :
    let X (a : Index j) := responseCalibrationOriginalAmplitude a r (n a)
    let m (a : Index j) := min 1 (radius a)⁻¹ * X a^2
    let a₀ := ∑ a, m a
    let c₂ := ∑ a, radius a * m a
    let H := ∑ a : Index j, if responseCalibrationRingIndex a ∈ responseCalibrationAnchorRings then X a else 0
    let U := ∑ a : Index j, if responseCalibrationRingIndex a ∈ responseCalibrationThirdRings j then
      Real.sqrt (radius a) * X a else 0
    (∑ B ∈ A, (1 + radius B.1 + radius B.2.1) *
      responseCalibrationOriginalRowMain B (σ B 2) r n) ≤ 6 * (a₀^2 + 2*a₀*c₂) * H^2 * U := by
  intro X m a₀ c₂ H U
  let xH (a : Index j) := if responseCalibrationRingIndex a ∈ responseCalibrationAnchorRings then X a else 0
  let xU (a : Index j) := if responseCalibrationRingIndex a ∈ responseCalibrationThirdRings j then
    Real.sqrt (radius a) * X a else 0
  let p (τ : Equiv.Perm (Fin 3)) (B : Assignment j) :=
    ((1+radius B.1+radius B.2.1) * m B.1 * m B.2.1) *
      xH (B.2.2 (τ 0)) * xH (B.2.2 (τ 1)) * xU (B.2.2 (τ 2))
  have hX (a : Index j) : 0 ≤ X a := div_nonneg (Real.sqrt_nonneg _) hr
  have hm (a : Index j) : 0 ≤ m a :=
    mul_nonneg (le_min zero_le_one (inv_nonneg.mpr (radius_pos a).le)) (sq_nonneg _)
  have hp (τ : Equiv.Perm (Fin 3)) (B : Assignment j) : 0 ≤ p τ B := by
    have hH (a : Index j) : 0 ≤ xH a := by dsimp only [xH]; split <;> first | exact hX _ | positivity
    have hU (a : Index j) : 0 ≤ xU a := by
      dsimp only [xU]
      split
      · exact mul_nonneg (Real.sqrt_nonneg _) (hX _)
      · exact le_rfl
    have hS : 0 ≤ 1 + radius B.1 + radius B.2.1 := by
      linarith [radius_pos B.1, radius_pos B.2.1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS (hm _)) (hm _))
      (hH _)) (hH _)) (hU _)
  calc
    _ = ∑ B ∈ A, p (σ B) B := by
      refine Finset.sum_congr rfl fun B hB => ?_
      obtain ⟨h₀,h₁,h₂⟩ := hσ B hB
      dsimp only [p, xH, xU]
      rw [ite_eq_left h₀, ite_eq_left h₁, ite_eq_left h₂]
      unfold responseCalibrationOriginalRowMain
      dsimp only
      change (1 + radius B.1 + radius B.2.1) *
        (m B.1 * m B.2.1 * (Real.sqrt (radius (B.2.2 (σ B 2))) * ∏ i : Fin 3, X (B.2.2 i))) = _
      rw [← Equiv.prod_comp (σ B) (fun i => X (B.2.2 i)), Fin.prod_univ_three]
      ring
    _ ≤ ∑ B ∈ A, ∑ τ, p τ B :=
      Finset.sum_le_sum fun B _ => Finset.single_le_sum (fun τ _ => hp τ B) (Finset.mem_univ (σ B))
    _ ≤ ∑ B : Assignment j, ∑ τ, p τ B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun B _ _ => Finset.sum_nonneg fun τ _ => hp τ B)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ τ, ∑ B : Assignment j, p τ B =
          (a₀*a₀ + c₂*a₀ + a₀*c₂) * H * H * U from fun τ =>
            assignment_product_sum τ m m xH xH xU]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_num [Fintype.card_perm]
      ring

end QG.Scalar.Scattering.ParticleCalibration
