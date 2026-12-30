import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSpectatorNorm
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! The scalar vacuum-column estimate on a common finite physical frame,
with the original Hilbert spectator at each label. -/

noncomputable section

open scoped Classical Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

variable {ι κ E H : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse physical action on every frame column is the conjugate
transpose of the matrix for its full forward action. -/
theorem partnerContactFrame_symm_action [DecidableEq κ]
    (f : κ → E →ₗᵢ[ℂ] H) (U : H ≃ₗᵢ[ℂ] H)
    (A : Matrix κ κ ℂ) (hA : A ∈ Matrix.unitaryGroup κ ℂ)
    (hU : ∀ j v, U (f j v) = ∑ i, A i j • f i v) (j : κ) (v : E) :
    U.symm (f j v) = ∑ i, Aᴴ i j • f i v := by
  apply U.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [map_sum, map_smul, hU, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hsum (i : κ) :
      (∑ k, (Aᴴ k j * A i k) • f i v) = (A * Aᴴ) i j • f i v := by
    rw [Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  simp_rw [hsum]
  rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hA]
  simp [Matrix.one_apply]

/-- A bound on the scalar columns selected by the vacuum embedding is
the same bound on the physical contact difference on their finite sum. -/
theorem partnerContactFrame_difference_norm_le
    (f : κ → E →ₗᵢ[ℂ] H) (hf : OrthogonalFamily ℂ (fun _ : κ => E) f)
    (e : ι ↪ κ) (v : ι → E)
    (U V : H ≃ₗᵢ[ℂ] H) (A B : Matrix κ κ ℂ)
    (hU : ∀ j w, U (f (e j) w) = ∑ i, A i (e j) • f i w)
    (hV : ∀ j w, V (f (e j) w) = ∑ i, B i (e j) • f i w)
    {R : ℝ} (hAB : ‖(A - B).submatrix id e‖ ≤ R) :
    let x := ∑ j, f (e j) (v j)
    ‖U x - V x‖ ≤ R * ‖x‖ := by
  let x := ∑ j, f (e j) (v j)
  let C := (A - B).submatrix id e
  have hdiff : U x - V x = ∑ i, f i (∑ j, C i j • v j) := by
    simp only [x, map_sum, hU, hV, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp [C, sub_smul]
  change ‖U x - V x‖ ≤ R * ‖x‖
  have hR := (norm_nonneg C).trans hAB
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg x))).mp
  rw [hdiff, mul_pow, hf.norm_sum _ Finset.univ]
  change _ ≤ R ^ 2 * ‖∑ j, f (e j) (v j)‖ ^ 2
  rw [(hf.comp e.injective).norm_sum v Finset.univ]
  exact partnerSpectator_sum_sq_norm_le_of_le C v hAB

/-- Transfer the two finite vacuum-column bounds for the forward
matrices and their adjoints to the same physical vacuum sum. -/
theorem partnerContactFrame_vacuum_bounds [DecidableEq κ]
    (f : κ → E →ₗᵢ[ℂ] H) (hf : OrthogonalFamily ℂ (fun _ : κ => E) f)
    (e : ι ↪ κ) (v : ι → E)
    (U V : H ≃ₗᵢ[ℂ] H) (A B : Matrix κ κ ℂ)
    (hA : A ∈ Matrix.unitaryGroup κ ℂ) (hB : B ∈ Matrix.unitaryGroup κ ℂ)
    (hU : ∀ j w, U (f j w) = ∑ i, A i j • f i w)
    (hV : ∀ j w, V (f j w) = ∑ i, B i j • f i w)
    {R : ℝ} (hforward : ‖(A - B).submatrix id e‖ ≤ R)
    (hinverse : ‖(Aᴴ - Bᴴ).submatrix id e‖ ≤ R) :
    let x := ∑ j, f (e j) (v j)
    ‖U x - V x‖ ≤ R * ‖x‖ ∧ ‖U.symm x - V.symm x‖ ≤ R * ‖x‖ := by
  exact ⟨partnerContactFrame_difference_norm_le f hf e v U V A B
    (fun j w => hU (e j) w) (fun j w => hV (e j) w) hforward,
    partnerContactFrame_difference_norm_le f hf e v U.symm V.symm Aᴴ Bᴴ
      (fun j w => partnerContactFrame_symm_action f U A hA hU (e j) w)
      (fun j w => partnerContactFrame_symm_action f V B hB hV (e j) w) hinverse⟩

end QG.Scalar.Microscopic
