import QG.Scalar.Scattering.Delay.DelayPieceProjection
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery

/-! Bessel bounds and dominated limits for the exact orthogonal momentum pieces. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay

private def fixedSubspace {H : Hilbert} (P : Op H) : Submodule ℂ H.E :=
  LinearMap.ker (P - 1 : Op H).toLinearMap

private theorem mem_fixedSubspace {H : Hilbert} (P : Op H) (v : H.E) :
    v ∈ fixedSubspace P ↔ P v = v := by
  simp [fixedSubspace, sub_eq_zero]

private theorem fixedSubspaces_orthogonal {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hA : ∀ i, (P i).adjoint = P i)
    (hD : ∀ ⦃i j⦄, i ≠ j → ∀ v, P i (P j v) = 0) :
    OrthogonalFamily ℂ (fun i => fixedSubspace (P i))
      (fun i => (fixedSubspace (P i)).subtypeₗᵢ) := by
  intro i j hij u v
  change ⟪(u : H.E), (v : H.E)⟫_ℂ = 0
  have hu := (mem_fixedSubspace (P i) u).mp u.property
  have hv := (mem_fixedSubspace (P j) v).mp v.property
  rw [← hu, ← (P i).adjoint_inner_right, hA]
  have hz : P i v = 0 := by rw [← hv, hD hij]
  rw [hz, inner_zero_right]

private theorem projection_norm_sq_summable {H : Hilbert} {ι : Type*} (P : ι → Op H)
    (hA : ∀ i, (P i).adjoint = P i)
    (hI : ∀ i v, P i (P i v) = P i v)
    (hD : ∀ ⦃i j⦄, i ≠ j → ∀ v, P i (P j v) = 0) (v : H.E) :
    Summable (fun i => ‖P i v‖ ^ 2) := by
  let V (i : ι) : fixedSubspace (P i) := ⟨P i v, (mem_fixedSubspace _ _).mpr (hI i v)⟩
  have hF := fixedSubspaces_orthogonal P hA hD
  apply summable_of_sum_le (c := ‖v‖^2) (fun i => sq_nonneg ‖P i v‖)
  intro s
  let w := ∑ i ∈ s, P i v
  have hw : ‖w‖ ^ 2 = ∑ i ∈ s, ‖P i v‖ ^ 2 := hF.norm_sum V s
  rw [← hw]
  have hinner (i : ι) : ⟪P i v, v⟫_ℂ = ⟪P i v, P i v⟫_ℂ := by
    calc
      _ = ⟪P i (P i v), v⟫_ℂ := by rw [hI]
      _ = _ := by rw [← (P i).adjoint_inner_right, hA]
  have hr : (⟪w, v⟫_ℂ).re = ‖w‖ ^ 2 := by
    simp only [w, sum_inner, hinner, inner_self_eq_norm_sq_to_K, Complex.re_sum,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact hw.symm
  have hb := (Complex.re_le_norm ⟪w, v⟫_ℂ).trans (norm_inner_le_norm w v)
  rw [hr, pow_two] at hb
  have hle : ‖w‖ ≤ ‖v‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg _
    · exact (mul_le_mul_iff_right₀ ((norm_nonneg _).lt_of_ne' hw)).mp hb
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private def delayPieceProjections {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (i : ℕ × ℤ) : Op x.H := Pna x d i.1 i.2

/-- Squared norms of the actual physical logarithmic pieces are summable. -/
theorem delayPiece_norm_sq_summable {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) (v : x.H.E) : Summable (fun i : ℕ × ℤ => ‖Pna x d i.1 i.2 v‖ ^ 2) :=
  projection_norm_sq_summable (delayPieceProjections x d)
    (fun i => (delayPna_selfAdjoint x d i.1 i.2).adjoint_eq)
    (fun i => delayPna_idempotent x d i.1 i.2)
    (fun _ _ h => delayPna_disjoint x d h) v

/-- A dominated family of piece outputs is summable on the physical Fock
space, with an exact squared norm identity for the resulting sum. -/
theorem delayPiece_hasSum_normSq {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {u : (ℕ × ℤ) → x.H.E} (hu : ∀ i, Pna x d i.1 i.2 (u i) = u i)
    (hs : Summable fun i => ‖u i‖ ^ 2) :
    HasSum u (∑' i, u i) ∧ ‖∑' i, u i‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
  let P := delayPieceProjections x d
  let V (i : ℕ × ℤ) : fixedSubspace (P i) := ⟨u i, (mem_fixedSubspace _ _).mpr (hu i)⟩
  have hF := fixedSubspaces_orthogonal P
    (fun i => (delayPna_selfAdjoint x d i.1 i.2).adjoint_eq)
    (fun _ _ h => delayPna_disjoint x d h)
  have hU : Summable u := (hF.summable_iff_norm_sq_summable V).mpr hs
  refine ⟨hU.hasSum, ?_⟩
  exact tendsto_nhds_unique_of_forall
    (hU.hasSum.norm.pow 2) hs.hasSum (fun s => hF.norm_sum V s)

/-- Strong convergence on fixed pieces, with a common bound on a square
summable column, gives strong convergence for the full orthogonal sum. -/
theorem delayPiece_sum_tendsto {c : Constants} (x : Realized c) {M : UpperMesh}
    (d : Design c M) {l : Filter ℝ} {f : ℝ → (ℕ × ℤ) → x.H.E}
    (hf : ∀ t i, Pna x d i.1 i.2 (f t i) = f t i)
    {B₀ : (ℕ × ℤ) → ℝ} (hB : Summable B₀) (hbound : ∀ t i, ‖f t i‖ ^ 2 ≤ B₀ i)
    (hlim : ∀ i, Tendsto (fun t => f t i) l (𝓝 0)) :
    Tendsto (fun t => ∑' i, f t i) l (𝓝 0) := by
  have hsq (i : ℕ × ℤ) : Tendsto (fun t => ‖f t i‖ ^ 2) l (𝓝 0) := by
    simpa using (hlim i).norm.pow 2
  have he := tendsto_tsum_of_dominated_convergence hB hsq
    (Eventually.of_forall fun t i => by simpa [abs_of_nonneg (sq_nonneg ‖f t i‖)] using hbound t i)
  have hs (t : ℝ) : Summable fun i => ‖f t i‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (hbound t) hB
  simp only [tsum_zero] at he
  have hsqsum := he.congr fun t => (delayPiece_hasSum_normSq x d (hf t) (hs t)).2.symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqsum.sqrt

end QG.Scalar.Scattering
