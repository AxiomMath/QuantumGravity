import QG.Scalar.Scattering.LateTime.Waves.LateTrialWave

/-! Uniform Cartesian size and secant bounds for unsymmetrized trials. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private lateTrialUnweight_bound lateTrialUnweight lateTrialInvJac
  from QG.Scalar.Scattering.LateTime.Waves.LateTrialWave

/-- Rescaling a smooth packet costs at most the same inverse power for
the Cartesian size and the global Lipschitz bound. -/
theorem late_trial_lip {c : Constants} {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) (hp : ∀ k ∈ P, ∀ i, k i ≠ 0) (hF : SmoothPackets c F P) :
    ∃ C ≥ (0 : ℝ), ∀ a ∈ Ioc (0 : ℝ) 1, ∀ u ∈ F,
      let v := cartesian c (rescalePacket a u)
      (∀ k i, ‖v k i‖ ≤ C/a^(2*n+1)) ∧
        (∀ k l i, ‖v k i - v l i‖ ≤ (C/a^(2*n+1))*‖k-l‖) := by
  obtain ⟨M, hM, hBound⟩ := lateTrialUnweight_bound hP hp hF
  let C := M * max 1 c.hbar
  have hMC : M ≤ C := le_mul_of_one_le_right hM (le_max_left _ _)
  have hHC : M*c.hbar ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) hM
  refine ⟨C, hM.trans hMC, ?_⟩
  intro a ha u hu v
  let r := a⁻¹
  let J (k : Shell n) : Shell n := (c.hbar*r) • k
  let w : ℂ := (((r * Real.sqrt r)^n : ℝ) : ℂ)
  have hr : 0 < r := inv_pos.mpr ha.1
  have hr₁ : 1 ≤ r := (one_le_inv₀ ha.1).mpr ha.2
  have hWeight : ‖w‖ ≤ r^(2*n) := by
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.2 (Or.inr hr₁)) hr.le
  have hRep (k : Shell n) (i : Spins n) : v k i = w * lateTrialUnweight c u i (J k) := by
    dsimp only [v]
    rw [cartesian_rescale c a ha.1 u]
    simp [w, J, r, lateTrialUnweight, lateTrialInvJac, dilatedSector, cartesian,
      div_eq_mul_inv, smul_smul]
  have hLip (i : Spins n) (k l : Shell n) :
      ‖lateTrialUnweight c u i k - lateTrialUnweight c u i l‖ ≤ M*‖k-l‖ :=
    (convex_univ : Convex ℝ (univ : Set (Shell n))).norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => (hBound u hu i).1.differentiable (by norm_num) q)
      (fun q _ => ((hBound u hu i).2 q).2) (mem_univ l) (mem_univ k)
  have hJ (k l : Shell n) : ‖J k - J l‖ = (c.hbar*r)*‖k-l‖ := by
    dsimp only [J]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg c.quantum.le hr.le)]
  have hScale : r^(2*n+1)*C = C/a^(2*n+1) := by
    simp only [r, inv_pow, div_eq_mul_inv, mul_comm]
  constructor
  · intro k i
    rw [hRep, norm_mul]
    exact (mul_le_mul (hWeight.trans (pow_le_pow_right₀ hr₁ (Nat.le_succ _)))
      (((hBound u hu i).2 (J k)).1.trans hMC) (norm_nonneg _) (by positivity)).trans_eq hScale
  · intro k l i
    rw [hRep k i, hRep l i, ← mul_sub, norm_mul]
    calc
      _ ≤ r^(2*n) * (M*‖J k-J l‖) :=
        mul_le_mul hWeight (hLip i (J k) (J l)) (norm_nonneg _) (by positivity)
      _ = (r^(2*n+1)*(M*c.hbar))*‖k-l‖ := by rw [hJ, pow_succ]; ring
      _ ≤ (r^(2*n+1)*C)*‖k-l‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHC (by positivity)) (norm_nonneg _)
      _ = _ := by rw [hScale]

end QG.Scalar.Scattering
