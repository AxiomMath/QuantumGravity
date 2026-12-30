import QG.Scalar.Geometry.MassVariation.MassRayStrongLiftGerm

/-! Joint continuity of the selected wide stationary ray, using only its
order-six norm bounds and finite-plane differentiability. -/

noncomputable section
open Set
open scoped Topology NNReal BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

private theorem scalarValue_lipschitz_uniform {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ≥0, ∀ p : ScalarCompletion 2, ‖p‖ ≤ M →
      LipschitzWith K (fun x : Space3 => scalarValue x p) := by
  let b (i : Axis) : ℝ :=
    ‖scalarDerivativeBCF [i] (by simp)‖ * ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖
  have hb (i : Axis) : 0 ≤ b i := mul_nonneg
    (norm_nonneg (scalarDerivativeBCF [i] (by simp)))
    (norm_nonneg (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ))
  let K : ℝ≥0 := ⟨(∑ i, b i) * M, mul_nonneg (Finset.sum_nonneg fun i _ => hb i) hM⟩
  refine ⟨K, fun p hp => ?_⟩
  change LipschitzWith K (⇑(scalarDerivativeBCF [] (by simp) p))
  apply lipschitzWith_of_nnnorm_fderiv_le
    ((scalarDerivativeBCF_contDiff p).differentiable one_ne_zero)
  intro x
  rw [← NNReal.coe_le_coe, coe_nnnorm, (scalarDerivativeBCF_hasFDerivAt p x).fderiv]
  calc
    _ ≤ ∑ i : Axis, ‖scalarDerivativeBCF [i] (by simp) p x •
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Axis, b i * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hr := ((scalarDerivativeBCF [i] (by simp) p).norm_coe_le_norm x).trans
        ((scalarDerivativeBCF [i] (by simp)).le_opNorm p)
      calc
        _ ≤ (‖scalarDerivativeBCF [i] (by simp)‖ * ‖p‖) *
            ‖(EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)‖ :=
          mul_le_mul_of_nonneg_right hr (norm_nonneg _)
        _ = b i * ‖p‖ := by unfold b; ring
        _ ≤ b i * M := mul_le_mul_of_nonneg_left hp (hb i)
    _ = K := (Finset.sum_mul ..).symm

/-- Every selected slot is jointly continuous along the actual wide
energy ray, with spatial Lipschitz constants uniform on the chart. -/
theorem onBranch_auxiliary_ray_continuousOn {y v : Amp} {a : Aux} {d : ℝ} {C : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d C solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) {I : Set ℝ}
    (hnear : ∀ t ∈ I, xNorm 6 (y + t • v - y) < d) (q : AuxiliarySlot) :
    ContinuousOn (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  obtain ⟨R, hR, hrep⟩ := exists_auxiliary_of_stationary
  let L := (Fintype.card SmallBranch.AuxCoordinate : ℝ) * max (C 0) 0
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let M := ‖slot q‖ * (R * L)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg (slot q)) (mul_nonneg hR.le hL)
  obtain ⟨K, hK⟩ := scalarValue_lipschitz_uniform hM
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
  · intro t ht
    let u := y + t • v
    have hu : SmoothEnergy u := fun m => x_add (hy m) (x_smul t (hv m))
    have hnorm : SmallBranch.auxNorm (solve u) ≤ L :=
      (onBranch_auxNorm_le_zeroth_bound hbranch hu (hnear t ht)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
    obtain ⟨p, he, _, hp⟩ := hrep (hbranch.2 u hu (hnear t ht)).1
      (R := L+1) ⟨onBranch_memLp_derivative hbranch hu (hnear t ht), by linarith⟩
    have hslot : ‖slot q p‖ ≤ M := ((slot q).le_opNorm p).trans
      (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left hnorm hR.le))
        (norm_nonneg (slot q)))
    change LipschitzOnWith K (auxiliarySlot (solve u) q) univ
    rw [← he, auxiliarySlot_realizeAux, lipschitzOnWith_univ]
    exact hK (slot q p) hslot
  · intro x _ t ht
    exact (onBranch_aux_value_contDiffAt hbranch hy hv (hnear t ht) q x 0).continuousAt.continuousWithinAt


end QG.Scalar.Geometry.Dirichlet
