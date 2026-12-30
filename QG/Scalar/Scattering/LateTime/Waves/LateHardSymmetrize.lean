import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm

private def late_shellPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Shell n ≃ₗᵢ[ℝ] Shell n where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n => Space3) σ.symm
  norm_map' q := by
    change ‖q ∘ σ‖ = ‖q‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm q (σ i))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        norm_le_pi_norm (q ∘ σ) (σ.symm i)

theorem late_smooth_symmetrize {c : Constants} {n : ℕ} {U : Set (Shell n)} {F : Set (Sector n)}
    (hU : IsCompact U) (hF : SmoothPackets c F U) :
    SmoothPackets c (symmetrize '' F) (permutedShellSet U) := by
  let f (u : Sector n) (i : Spins n) := fun q => u q i
  let g (u : Sector n) (i : Spins n) (σ : Equiv.Perm (Fin n)) :=
    f u (i ∘ σ) ∘ late_shellPerm σ
  have hAvg (u : Sector n) (i : Spins n) :
      f (symmetrize u) i = (n.factorial : ℂ)⁻¹ • (fun q => ∑ σ, g u i σ q) := by
    funext q
    change (∑ σ : Equiv.Perm (Fin n), u (q ∘ σ) (i ∘ σ)) / (n.factorial : ℂ) =
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), u (q ∘ σ) (i ∘ σ)
    exact div_eq_inv_mul _ _
  have hSmooth (u : Sector n) (hu : u ∈ F) (i : Spins n) (σ : Equiv.Perm (Fin n)) (m : ℕ) :
      ContDiff ℝ m (g u i σ) :=
    ((hF.1 u hu).2.2 (i ∘ σ) m).comp (late_shellPerm σ).contDiff
  have hSum (u : Sector n) (hu : u ∈ F) (i : Spins n) (m : ℕ) :
      ContDiff ℝ m (fun q => ∑ σ, g u i σ q) :=
    ContDiff.sum (fun σ _ => hSmooth u hu i σ m)
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have hOrdered := ordered_symmetrize (hF.1 u hu).1.1
      exact ⟨hOrdered.1, hOrdered.2.2⟩
    · apply Eventually.of_forall
      intro q hq
      funext i
      have hz (σ : Equiv.Perm (Fin n)) : u (q ∘ σ) (i ∘ σ) = 0 := by
        by_contra hn
        exact hq ⟨σ, fastFive_mem_of_smooth_ne_zero hU.isClosed hF hu hn⟩
      simp only [symmetrize, hz, Finset.sum_const_zero, zero_div, Pi.zero_apply]
    · rw [fastTimed_cartesian_symmetrize]
      have hOrdered := ordered_symmetrize (hF.1 u hu).2.1
      exact ⟨hOrdered.1, hOrdered.2.2⟩
    · intro i m
      change ContDiff ℝ m (f (symmetrize u) i)
      rw [hAvg]
      exact (hSum u hu i m).const_smul (n.factorial : ℂ)⁻¹
  · intro m
    obtain ⟨B, hB⟩ := hF.2 m
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ i q
    have hTerm (σ : Equiv.Perm (Fin n)) : ‖iteratedFDeriv ℝ m (g u i σ) q‖ ≤ B :=
      ((late_shellPerm σ).norm_iteratedFDeriv_comp_right (f u (i ∘ σ)) q m).trans_le (hB u hu _ _)
    change ‖iteratedFDeriv ℝ m (f (symmetrize u) i) q‖ ≤ B
    rw [hAvg, iteratedFDeriv_const_smul_apply (a := (n.factorial : ℂ)⁻¹) (hSum u hu i m).contDiffAt,
      iteratedFDeriv_fun_sum_apply (fun σ _ => (hSmooth u hu i σ m).contDiffAt), norm_smul]
    calc
      _ ≤ ‖(n.factorial : ℂ)⁻¹‖ * ∑ _ : Equiv.Perm (Fin n), B :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hTerm σ)) (norm_nonneg _)
      _ = B := by
        rw [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end QG.Scalar.Scattering
