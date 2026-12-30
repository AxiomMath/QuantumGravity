import QG.Boson.Removal
import QG.Scalar.Fields.Transfers.MovingHardSpectatorBlock
import Mathlib.GroupTheory.Perm.Finite

/-! The Bose projection on the original labelled hard sector. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Canonical.LogMass
open private permModes permModes_apply permModes_preserving from QG.Boson.Removal

variable {j : ℕ}

private def hardModePermutation (σ : Equiv.Perm (Fin j)) :
    Lp ℂ 2 (dm j) →ₗᵢ[ℂ] Lp ℂ 2 (dm j) :=
  Lp.compMeasurePreservingₗᵢ ℂ (permModes σ) (permModes_preserving σ)

private theorem hardModePermutation_ae (σ : Equiv.Perm (Fin j)) (u : Lp ℂ 2 (dm j)) :
    ⇑(hardModePermutation σ u) =ᵐ[dm j] u ∘ permModes σ :=
  Lp.coeFn_compMeasurePreserving u (permModes_preserving σ)

private theorem hardModePermutation_mul (σ τ : Equiv.Perm (Fin j)) (u : Lp ℂ 2 (dm j)) :
    hardModePermutation σ (hardModePermutation τ u) = hardModePermutation (σ*τ) u := by
  apply Lp.ext
  filter_upwards [hardModePermutation_ae σ (hardModePermutation τ u),
    (permModes_preserving σ).quasiMeasurePreserving.ae (hardModePermutation_ae τ u),
    hardModePermutation_ae (σ*τ) u] with z h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, permModes_apply, permModes_apply, permModes_apply]
  rfl

private theorem hardModePermutation_one (u : Lp ℂ 2 (dm j)) :
    hardModePermutation 1 u = u := by
  apply Lp.ext
  filter_upwards [hardModePermutation_ae 1 u] with z hz
  rw [hz, Function.comp_apply, permModes_apply]
  rfl

private theorem hardModePermutation_adjoint (σ : Equiv.Perm (Fin j)) :
    (hardModePermutation σ).toContinuousLinearMap.adjoint =
      (hardModePermutation σ⁻¹).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪hardModePermutation σ v, u⟫_ℂ = ⟪v, hardModePermutation σ⁻¹ u⟫_ℂ
  simpa only [hardModePermutation_mul, mul_inv_cancel, hardModePermutation_one] using
    (hardModePermutation σ).inner_map_map v (hardModePermutation σ⁻¹ u)

/-- Orthogonal Bose averaging over the actual paired spin and momentum
permutations. The coefficient is exactly the reciprocal factorial. -/
def hardBoseSymmetrizer (j : ℕ) : Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) :=
  (↑j.factorial : ℂ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin j), (hardModePermutation σ).toContinuousLinearMap

theorem hardBoseSymmetrizer_ae (j : ℕ) (u : Lp ℂ 2 (dm j)) :
    ⇑(hardBoseSymmetrizer j u) =ᵐ[dm j] fun z => symmetrize (fun k d => u (k,d)) z.1 z.2 := by
  let v (σ : Equiv.Perm (Fin j)) := hardModePermutation σ u
  have h (σ : Equiv.Perm (Fin j)) := hardModePermutation_ae σ u
  simp only [hardBoseSymmetrizer, smul_apply, sum_apply]
  change ⇑((↑j.factorial : ℂ)⁻¹ • (∑ σ, v σ)) =ᵐ[dm j] _
  filter_upwards [Lp.coeFn_smul (↑j.factorial : ℂ)⁻¹ (∑ σ, v σ),
    Lp.coeFn_finsetSum Finset.univ v, ae_all_iff.mpr h] with z hz hsum hv
  rw [hz, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_apply, symmetrize, div_eq_mul_inv, mul_comm]
  exact congrArg (fun y : ℂ => y * (↑j.factorial : ℂ)⁻¹)
    (Finset.sum_congr rfl fun σ _ => by simpa only [Function.comp_apply, permModes_apply] using hv σ)

theorem hardBoseSymmetrizer_norm (j : ℕ) : ‖hardBoseSymmetrizer j‖ ≤ 1 := by
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [hardBoseSymmetrizer, norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hj.le)).trans ?_
  have h (σ : Equiv.Perm (Fin j)) : ‖(hardModePermutation σ).toContinuousLinearMap‖ ≤ 1 :=
    (hardModePermutation σ).norm_toContinuousLinearMap_le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ)
    (inv_nonneg.mpr hj.le)).trans_eq ?_
  simp [Fintype.card_perm, inv_mul_cancel₀ hj.ne']

theorem hardBoseSymmetrizer_selfAdjoint (j : ℕ) : IsSelfAdjoint (hardBoseSymmetrizer j) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [hardBoseSymmetrizer, map_smulₛₗ, map_inv₀, map_natCast, map_sum,
    hardModePermutation_adjoint]
  exact congrArg (fun A : Lp ℂ 2 (dm j) →L[ℂ] Lp ℂ 2 (dm j) =>
    (↑j.factorial : ℂ)⁻¹ • A)
    ((Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin j))))
      (fun σ => (hardModePermutation σ).toContinuousLinearMap))

private theorem hardModePermutation_bose (σ : Equiv.Perm (Fin j)) (u : Lp ℂ 2 (dm j)) :
    hardModePermutation σ (hardBoseSymmetrizer j u) = hardBoseSymmetrizer j u := by
  simp only [hardBoseSymmetrizer, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum, hardModePermutation_mul]
  exact congrArg (fun v : Lp ℂ 2 (dm j) => (↑j.factorial : ℂ)⁻¹ • v)
    ((Equiv.sum_comp (Equiv.mulLeft σ)) (fun τ => hardModePermutation τ u))

theorem hardBoseSymmetrizer_eq_self_iff (u : Lp ℂ 2 (dm j)) :
    hardBoseSymmetrizer j u = u ↔ ∀ σ, hardModePermutation σ u = u := by
  constructor
  · intro hu σ
    simpa only [hu] using hardModePermutation_bose σ u
  · intro hu
    have hj : (0 : ℂ) ≠ j.factorial := by exact_mod_cast (Nat.factorial_ne_zero j).symm
    simp [hardBoseSymmetrizer, hu, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hj.symm]

theorem hardBoseSymmetrizer_idempotent (u : Lp ℂ 2 (dm j)) :
    hardBoseSymmetrizer j (hardBoseSymmetrizer j u) = hardBoseSymmetrizer j u :=
  (hardBoseSymmetrizer_eq_self_iff _).mpr fun σ => hardModePermutation_bose σ u

private theorem hardModePermutation_free (c : Constants) (t : ℝ)
    (σ : Equiv.Perm (Fin j)) (u : Lp ℂ 2 (dm j)) :
    hardModePermutation σ (hardSpectatorOriginalFree c j t u) =
      hardSpectatorOriginalFree c j t (hardModePermutation σ u) := by
  apply Lp.ext
  filter_upwards [hardModePermutation_ae σ (hardSpectatorOriginalFree c j t u),
    (permModes_preserving σ).quasiMeasurePreserving.ae (hardSpectatorOriginalFree_ae c j t u),
    hardSpectatorOriginalFree_ae c j t (hardModePermutation σ u),
    hardModePermutation_ae σ u] with z h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₁ h₂ h₄
  rw [h₁, h₂, h₃, h₄, permModes_apply]
  have hE : (freeTotal c.hbar (z.1 ∘ σ)).1 = (freeTotal c.hbar z.1).1 := by
    simp only [freeTotal_time, Function.comp_apply]
    exact Equiv.sum_comp σ (fun i : Fin j => c.hbar * ‖z.1 i‖)
  rw [hE]

theorem hardBoseSymmetrizer_free (c : Constants) (j : ℕ) (t : ℝ) (u : Lp ℂ 2 (dm j)) :
    hardBoseSymmetrizer j (hardSpectatorOriginalFree c j t u) =
      hardSpectatorOriginalFree c j t (hardBoseSymmetrizer j u) := by
  simp only [hardBoseSymmetrizer, smul_apply, sum_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_smul, map_sum, hardModePermutation_free]

end QG.Scalar.Fields
