import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements
import QG.Scalar.Laboratory.Newton.Densities.NewtonSeriesJet

/-! Uniform strong derivative bounds from geometrically bounded increments. -/

noncomputable section

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open ContinuousMultilinearMap

/-- One constant controls each fixed-order derivative of every partial sum.
The bound is linear in the coefficient bound and uniform in the degree offset. -/
theorem newton_increment_jets {B r : ℝ} (hB : 0 < B) (_hr : 0 ≤ r)
    (hBr : B*r < 1) (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ {C : ℝ}, 0 ≤ C → ∀ {d : ℕ} (f : ℕ → E → F),
      (∀ n, ∃ p : ContinuousMultilinearMap ℝ (fun _ : Fin (n+d) => E) F,
        newtonIncrement f n = (fun x => p (fun _ => x)) ∧ ‖p‖ ≤ C * B^(n+d)) →
      ∀ N x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ k (f N) x‖ ≤ M*C := by
  classical
  obtain ⟨M, hM, hSeries⟩ :=
    newton_series_jet_bound (E := E) (F := F) (C := 1) (by norm_num) hB hBr k
  refine ⟨M, hM, ?_⟩
  intro C hC d f hCoeff N x hx
  choose p hp hNorm using hCoeff
  by_cases hCzero : C = 0
  · have hpzero (n : ℕ) : p n = 0 := by
      apply norm_eq_zero.mp (le_antisymm _ (norm_nonneg _))
      simpa only [hCzero, zero_mul] using hNorm n
    have hfzero : f N = 0 := by
      funext y
      rw [← newton_increment_sum f N y]
      simp only [hp, hpzero, zero_apply, Finset.sum_const_zero, Pi.zero_apply]
    simp [hfzero, hCzero, iteratedFDeriv_zero]
  · have hInv : 0 ≤ C⁻¹ := inv_nonneg.mpr hC
    let q : FormalMultilinearSeries ℝ E F := fun m =>
      if hm : d ≤ m then
        C⁻¹ • domDomCongr (finCongr (Nat.sub_add_cancel hm)) (p (m-d))
      else 0
    have hq (m : ℕ) : ‖q m‖ ≤ 1 * B^m := by
      dsimp only [q]
      simp only [one_mul]
      by_cases hm : d ≤ m
      · rw [dite_eq_left hm, norm_smul, Real.norm_of_nonneg hInv, norm_domDomCongr]
        calc
          _ ≤ C⁻¹ * (C * B^(m-d+d)) := mul_le_mul_of_nonneg_left (hNorm _) hInv
          _ = B^m := by rw [Nat.sub_add_cancel hm, ← mul_assoc, inv_mul_cancel₀ hCzero, one_mul]
      · rw [dite_eq_right hm, norm_zero]
        exact pow_nonneg hB.le _
    have hDiagonal (n : ℕ) (y : E) :
        q (n+d) (fun _ => y) = C⁻¹ • newtonIncrement f n y := by
      dsimp only [q]
      rw [dite_eq_left (Nat.le_add_left d n), smul_apply, domDomCongr_apply]
      change C⁻¹ • p (n+d-d) (fun _ => y) = _
      rw [Nat.add_sub_cancel, hp]
    let s := (Finset.range (N+1)).map (addRightEmbedding d)
    let g (y : E) := ∑ m ∈ s, q m (fun _ => y)
    have hEq : f N = fun y => C • g y := by
      funext y
      dsimp only [g, s]
      rw [Finset.sum_map]
      change f N y = C • ∑ n ∈ Finset.range (N+1), q (n+d) (fun _ => y)
      simp only [hDiagonal, ← Finset.smul_sum,
        newton_increment_sum, smul_smul, mul_inv_cancel₀ hCzero, one_smul]
    have hg : ContDiffAt ℝ k g x :=
      ContDiffAt.sum (fun m _ => (newton_diagonal_contDiff (q m) k).contDiffAt)
    have hBound : ‖iteratedFDeriv ℝ k g x‖ ≤ M := hSeries q hq s x hx
    rw [hEq, iteratedFDeriv_const_smul_apply' hg, norm_smul, Real.norm_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left hBound hC).trans_eq (mul_comm _ _)

end QG.Scalar.Laboratory
