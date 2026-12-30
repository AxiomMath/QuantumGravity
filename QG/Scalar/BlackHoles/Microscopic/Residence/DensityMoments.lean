import Mathlib.Analysis.Matrix.PosDef
import QG.Scalar.BlackHoles.Microscopic.Residence.HaarTwoCopy

/-! Haar word variance on positive contractions and normalized densities. -/

noncomputable section

open MeasureTheory Unitary
open scoped BigOperators Classical ComplexOrder Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Microscopic

private theorem trace_matrix_square {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    Matrix.trace (M * M) = ∑ j, ((hM.eigenvalues j : ℂ) ^ 2) := by
  let D := Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ))
  let e := conjStarAlgAut ℂ _ hM.eigenvectorUnitary
  have he : M = e D := hM.spectral_theorem
  calc
    _ = Matrix.trace (e (D * D)) := by rw [map_mul, ← he]
    _ = Matrix.trace (D * D) := by
      dsimp only [e]
      rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]

private theorem sum_sq_le_sq_sum {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i ^ 2) ≤ (∑ i, x i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) (hx i)

private theorem effect_eigenvalue_le_one {n : ℕ} {F : Matrix (Fin n) (Fin n) ℂ}
    (hF : F.PosSemidef) (hbound : (1 - F).PosSemidef) (i : Fin n) :
    hF.isHermitian.eigenvalues i ≤ 1 := by
  let v := hF.isHermitian.eigenvectorBasis i
  have h := hbound.re_dotProduct_nonneg v.ofLp
  have he := hF.isHermitian.eigenvalues_eq i
  change hF.isHermitian.eigenvalues i = (star v.ofLp ⬝ᵥ (F *ᵥ v.ofLp)).re at he
  change 0 ≤ (star v.ofLp ⬝ᵥ ((1 - F) *ᵥ v.ofLp)).re at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, ← he] at h
  have hone : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
    simp [v, hF.isHermitian.eigenvectorBasis.orthonormal.1 i]
  rw [hone] at h
  linarith

/-- The one-word variance for an arbitrary mixed unit-trace positive input.
The effect is a positive contraction in matrix order, and the measure is
normalized Haar at that source. -/
theorem mixerHaarDensityWordVariance_le {n : ℕ} (hn : 2 ≤ n)
    {F ρ : Matrix (Fin n) (Fin n) ℂ} (hF : F.PosSemidef) (hFone : (1 - F).PosSemidef)
    (hρ : ρ.PosSemidef) (hρTrace : Matrix.trace ρ = 1) :
    let p := (Matrix.trace F).re / (n : ℝ)
    (∫ u : LevelMixer n, ((Matrix.trace (u.valᴴ * F * u.val * ρ)).re - p) ^ 2
      ∂levelMixerHaar n) ≤ 2 * p / (n : ℝ) := by
  let x := hF.isHermitian.eigenvalues
  let y := hρ.isHermitian.eigenvalues
  let d := (n : ℝ)
  let p := (∑ i, x i) / d
  let f := (∑ i, x i ^ 2) / d
  let purity := ∑ i, y i ^ 2
  have hd : 0 < d := by
    change 0 < (n : ℝ)
    exact_mod_cast (show 0 < n by omega)
  have hx (i) : 0 ≤ x i := hF.eigenvalues_nonneg i
  have hy (i) : 0 ≤ y i := hρ.eigenvalues_nonneg i
  have hFTrace : Matrix.trace F = ((∑ i, x i : ℝ) : ℂ) := by
    rw [hF.isHermitian.trace_eq_sum_eigenvalues]
    push_cast
    rfl
  have hpTrace : Matrix.trace F = (n : ℂ) * (p : ℂ) := by
    rw [hFTrace]
    exact_mod_cast (mul_div_cancel₀ (∑ i, x i) hd.ne').symm
  have hfTrace : Matrix.trace (F * F) = (n : ℂ) * (f : ℂ) := by
    rw [trace_matrix_square hF.isHermitian]
    have hscale : d * f = ∑ i, x i ^ 2 := by
      dsimp only [f]
      rw [mul_comm, div_mul_cancel₀ _ hd.ne']
    exact_mod_cast hscale.symm
  have hρPurity : Matrix.trace (ρ * ρ) = (purity : ℂ) := by
    rw [trace_matrix_square hρ.isHermitian]
    dsimp only [purity, y]
    push_cast
    rfl
  have hysum : (∑ i, y i) = 1 := by
    have ht := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρTrace] at ht
    apply Complex.ofReal_injective
    push_cast
    exact ht.symm
  have hpurity : purity ≤ 1 := by
    simpa only [hysum, one_pow] using sum_sq_le_sq_sum y hy
  have hp : 0 ≤ p := div_nonneg (Finset.sum_nonneg fun i _ => hx i) hd.le
  have hvariance : p ^ 2 ≤ f := by
    dsimp only [p, f]
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    rw [Finset.card_univ, Fintype.card_fin] at h
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hd) hd]
    calc
      _ ≤ (d * ∑ i, x i ^ 2) * d := mul_le_mul_of_nonneg_right h hd.le
      _ = _ := by ring
  have hcontract : f ≤ p := by
    apply div_le_div_of_nonneg_right _ hd.le
    exact Finset.sum_le_sum fun i _ => by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left (effect_eigenvalue_le_one hF hFone i) (hx i)
  have htrace : f ≤ d * p ^ 2 := by
    dsimp only [f, p]
    rw [div_pow, div_le_iff₀ hd]
    field_simp [hd.ne']
    exact sum_sq_le_sq_sum x hx
  have hnormalize : (Matrix.trace F).re / (n : ℝ) = p := by rw [hFTrace, Complex.ofReal_re]
  rw [hnormalize]
  exact mixerHaarWordSecondMoment_le hn F ρ hF.isHermitian hρ.isHermitian hρTrace hρPurity
    hpTrace hfTrace hp hvariance hcontract htrace hpurity

end QG.Scalar.Microscopic
