import QG.Scalar.Scattering.LateTime.Waves.LateTreeFlight

/-! Ordered flight operations and their coefficient bounds. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson

variable {n m : ℕ} {a b δ η D : ℝ}

/-- The dated mode is square integrable in each spin component. -/
theorem late_group_mode_l2 {ρ : Fin m → Fin n} {v : Sector m}
    (hD : 0 ≤ D) (h : LateTreeProfile v δ D) (t : ℝ) : FastTreeL2 (lateGroupMode ρ v t) := by
  intro i
  have hLip : LipschitzWith ⟨D,hD⟩ (fun k : Shell m => v k i) := by
    apply LipschitzWith.of_dist_le_mul
    intro k l
    rw [dist_eq_norm, dist_eq_norm]
    exact h.lip k l i
  have hGrouped (j : Fin n) : Continuous (fun k : Shell m => lateGrouped ρ k j) := by
    unfold lateGrouped
    refine continuous_finsetSum _ fun l _ => ?_
    by_cases hj : ρ l = j
    · simpa only [ite_eq_left hj] using (continuous_apply l : Continuous (fun k : Shell m => k l))
    · simpa only [ite_eq_right hj] using (continuous_const : Continuous (fun _ : Shell m => (0 : Space3)))
  have hPhase : Continuous (lateGroupPhase ρ t) := by
    have hSum : Continuous (fun k : Shell m => ∑ j, ‖lateGrouped ρ k j‖) :=
      continuous_finsetSum _ fun j _ => (hGrouped j).norm
    have hCis : Continuous cis := by unfold cis; fun_prop
    exact hCis.comp (continuous_const.mul hSum)
  have hSupp : HasCompactSupport (fun k : Shell m => lateGroupMode ρ v t k i) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Shell m) 1) fun k hk => ?_
    have hv : v k i = 0 := by
      by_contra hn
      exact hk (mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (fun j => (h.support k i hn j).2)))
    simp only [lateGroupMode, hv, mul_zero]
  exact (hPhase.mul hLip.continuous).memLp_of_hasCompactSupport hSupp

theorem LateTreeFlight.l2 {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D)
    (t : ℝ) : FastTreeL2 (u t) := by
  induction h with
  | mode hD hp _ => exact late_group_mode_l2 hD hp t
  | error _ hl _ _ => exact hl t
  | add _ _ ih ig => exact fun i => (ih i).add (ig i)
  | congr _ he ih => exact fun i => (ih i).ae_eq ((he t).mono fun _ hk => congrFun hk i)
  | mono _ _ ih => exact ih

private theorem lateTreeOperations_perm_box {v : Sector m} (h : LateTreeBox v δ D)
    (σ : Equiv.Perm (Fin m)) : LateTreeBox (fastTreePerm σ v) δ D := by
  refine ⟨fun k i => h.size (k ∘ σ) (i ∘ σ), fun k i hn j => ?_⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    h.support (k ∘ σ) (i ∘ σ) hn (σ.symm j)

theorem LateTreeFlight.perm {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D)
    (σ : Equiv.Perm (Fin m)) : LateTreeFlight n a b δ η (fun t => fastTreePerm σ (u t)) D := by
  induction h with
  | @mode ρ v D hD hp hu =>
    have hProfile : LateTreeProfile (fastTreePerm σ v) δ D := by
      refine ⟨lateTreeOperations_perm_box hp.toLateTreeBox σ, fun k l i => ?_⟩
      have hDist : ‖(k ∘ σ) - (l ∘ σ)‖ ≤ ‖k-l‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => norm_le_pi_norm (k-l) (σ j))
      exact (hp.lip (k ∘ σ) (l ∘ σ) (i ∘ σ)).trans (mul_le_mul_of_nonneg_left hDist hD)
    have hBand : LateGroupBand (ρ ∘ σ.symm) (fastTreePerm σ v) a b := by
      intro k i hn j
      rw [lateGrouped_perm]
      exact hu (k ∘ σ) (i ∘ σ) hn j
    refine (LateTreeFlight.mode hD hProfile hBand).congr fun t => Eventually.of_forall fun k => ?_
    funext i
    simp only [lateGroupMode, lateGroupPhase, fastTreePerm, lateGrouped_perm]
  | error hD hl h₀ he =>
    exact .error hD
      (fun t i => (hl t (i ∘ σ)).comp_measurePreserving (shell_perm_preserving σ))
      (fun hn t => congrArg (fastTreePerm σ) (h₀ hn t))
      (fun t ht => lateTreeOperations_perm_box (he t ht) σ)
  | add _ _ ih ig => exact ih.add ig
  | congr _ he ih =>
    refine ih.congr fun t => ((shell_perm_preserving σ).quasiMeasurePreserving.ae (he t)).mono ?_
    intro k hk
    funext i
    exact congrFun hk (i ∘ σ)
  | mono _ hle ih => exact ih.mono hle

private theorem lateTreeOperations_smul_box {v : Sector m} (h : LateTreeBox v δ D) (z : ℂ) :
    LateTreeBox (z • v) δ (‖z‖*D) := by
  refine ⟨fun k i => ?_, fun k i hn => h.support k i (right_ne_zero_of_mul hn)⟩
  change ‖z * v k i‖ ≤ ‖z‖*D
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.size k i) (norm_nonneg _)

theorem LateTreeFlight.smul {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D) (z : ℂ) :
    LateTreeFlight n a b δ η (fun t => z • u t) (‖z‖*D) := by
  induction h with
  | @mode ρ v D hD hp hu =>
    have hProfile : LateTreeProfile (z • v) δ (‖z‖*D) := by
      refine ⟨lateTreeOperations_smul_box hp.toLateTreeBox z, fun k l i => ?_⟩
      change ‖z * v k i - z * v l i‖ ≤ (‖z‖*D)*‖k-l‖
      rw [← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp.lip k l i) (norm_nonneg _)
    have hBand : LateGroupBand ρ (z • v) a b := by
      intro k i hn
      exact hu k i (right_ne_zero_of_mul hn)
    refine (LateTreeFlight.mode (mul_nonneg (norm_nonneg _) hD) hProfile hBand).congr
      fun t => Eventually.of_forall fun k => ?_
    funext i
    change lateGroupPhase ρ t k * (z * v k i) = z * (lateGroupPhase ρ t k * v k i)
    rw [mul_left_comm]
  | error hD hl h₀ he =>
    refine .error (mul_nonneg (norm_nonneg _) hD) (fun t i => (hl t i).const_mul z)
      (fun hn t => by simp only [h₀ hn t, smul_zero]) (fun t ht => ?_)
    simpa only [mul_assoc] using lateTreeOperations_smul_box (he t ht) z
  | add _ _ ih ig => simpa only [mul_add, smul_add] using ih.add ig
  | congr _ he ih =>
    refine ih.congr fun t => (he t).mono fun k hk => ?_
    funext i
    exact congrArg (z * ·) (congrFun hk i)
  | mono _ hle ih => exact ih.mono (mul_le_mul_of_nonneg_left hle (norm_nonneg _))

/-- Averaging the permuted flights keeps the original coefficient budget. -/
theorem LateTreeFlight.symm {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D) :
    LateTreeFlight n a b δ η (fun t => symmetrize (u t)) D := by
  have hs := LateTreeFlight.sum Finset.univ (u := fun (σ : Equiv.Perm (Fin m)) t => fastTreePerm σ (u t))
    (fun σ _ => h.perm σ)
  have hBudget : ‖(m.factorial : ℂ)⁻¹‖ * (∑ _ : Equiv.Perm (Fin m), D) = D := by
    rw [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hAvg := hs.smul (m.factorial : ℂ)⁻¹
  rw [hBudget] at hAvg
  refine hAvg.congr fun t => Eventually.of_forall fun k => ?_
  funext i
  simp only [symmetrize, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, fastTreePerm, div_eq_mul_inv]
  rw [mul_comm]

end QG.Scalar.Scattering
