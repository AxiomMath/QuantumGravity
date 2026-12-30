import QG.Scalar.Scattering.Products.OrderedExtension
import QG.Scalar.Scattering.Products.OrderedPower
import QG.Scalar.Scattering.Products.OrderedTensor

/-! The homogeneous number split into two ordered tensor factors. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private extendHilbertFamily from QG.Scalar.Scattering.Products.OrderedExtension
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

private theorem orderedSplit_gram (r n : ℕ) (u v : realFrameSpace) :
    ⟪orderedPure (orderedPower S r u) (orderedPower S n u),
      orderedPure (orderedPower S r v) (orderedPower S n v)⟫_ℂ =
    ((r+n).choose r : ℂ) * ⟪orderedPower S (r+n) u, orderedPower S (r+n) v⟫_ℂ := by
  rw [orderedPure_inner, orderedPower_inner, orderedPower_inner, orderedPower_inner, pow_add]
  have hFac : ((r+n).choose r : ℂ) * (r.factorial : ℂ) * (n.factorial : ℂ) =
      ((r+n).factorial : ℂ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n r
    rw [Nat.add_comm n r, mul_right_comm _ n.factorial r.factorial] at h
    exact_mod_cast h
  have hr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrn : ((r+n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  rw [← hFac]
  ring

private theorem orderedSplit_exists (r n : ℕ) :
    ∃ T : H.E →L[ℂ] OrderedTensor H.E H.E,
      (∀ u, T (orderedPower S (r+n) u) =
        orderedPure (orderedPower S r u) (orderedPower S n u)) ∧
      ∀ v, ‖T v‖ ≤ Real.sqrt ((r+n).choose r) * ‖v‖ := by
  let p := orderedPower S (r+n)
  let q (u : realFrameSpace) := orderedPure (orderedPower S r u) (orderedPower S n u)
  refine extendHilbertFamily p q (Real.sqrt_nonneg _) fun k u z => ?_
  have hGram (x y : realFrameSpace) :
      ⟪q x, q y⟫_ℂ = ((r+n).choose r : ℂ) * ⟪p x, p y⟫_ℂ :=
    orderedSplit_gram S r n x y
  have hSum :
      ⟪∑ i, z i • q (u i), ∑ i, z i • q (u i)⟫_ℂ =
        ((r+n).choose r : ℂ) * ⟪∑ i, z i • p (u i), ∑ i, z i • p (u i)⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hGram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hNorm : ‖∑ i, z i • q (u i)‖ ^ 2 =
      ((r+n).choose r : ℝ) * ‖∑ i, z i • p (u i)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), hSum]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [hNorm, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Split the ((r+n))-particle input into the (r)- and (n)-particle
tensor factors, with the normalization of the exponential powers. -/
def orderedSplit (r n : ℕ) : H.E →L[ℂ] OrderedTensor H.E H.E :=
  (orderedSplit_exists S r n).choose.comp (orderedCount S (r+n))

theorem orderedSplit_power (r n : ℕ) (u : realFrameSpace) :
    orderedSplit S r n (orderedPower S (r+n) u) =
      orderedPure (orderedPower S r u) (orderedPower S n u) := by
  rw [orderedSplit, ContinuousLinearMap.comp_apply, orderedCount_power]
  exact (orderedSplit_exists S r n).choose_spec.1 u

theorem orderedSplit_count (r n : ℕ) (v : H.E) :
    orderedSplit S r n (orderedCount S (r+n) v) = orderedSplit S r n v := by
  change (orderedSplit_exists S r n).choose (orderedCount S (r+n) (orderedCount S (r+n) v)) =
    (orderedSplit_exists S r n).choose (orderedCount S (r+n) v)
  rw [orderedCount_count, ite_eq_left rfl]

theorem orderedSplit_exp (r n : ℕ) (u : realFrameSpace) :
    orderedSplit S r n (S.expVec (configuration u)) =
      orderedPure (orderedPower S r u) (orderedPower S n u) := by
  rw [← orderedSplit_count S r n (S.expVec (configuration u))]
  exact orderedSplit_power S r n u

theorem orderedSplit_norm_le (r n : ℕ) :
    ‖orderedSplit S r n‖ ≤ Real.sqrt ((r+n).choose r) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hProj : ‖orderedCount S (r+n) v‖ ≤ ‖v‖ :=
    (fromSpectral (ShellObservable.number.spectral S)).toEvents.contract
      (measurableSet_singleton _) v
  exact ((orderedSplit_exists S r n).choose_spec.2 _).trans
    (mul_le_mul_of_nonneg_left hProj (Real.sqrt_nonneg _))

theorem orderedSplit_adjoint (r n : ℕ) (v : H.E) :
    (orderedSplit S r n).adjoint (orderedSplit S r n v) =
      ((r+n).choose r : ℂ) • orderedCount S (r+n) v := by
  let A := orderedSplit S r n
  let P := orderedCount S (r+n)
  let q (u : realFrameSpace) := S.expVec (configuration u)
  let c : ℂ := (r+n).choose r
  have hOp : A.adjoint.comp A = c • P := by
    apply onTotal (config_total S)
    intro y
    apply eqByTotal (config_total S)
    intro x
    change ⟪q x, A.adjoint (A (q y))⟫_ℂ = ⟪q x, c • P (q y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    change ⟪orderedSplit S r n (q x), orderedSplit S r n (q y)⟫_ℂ = _
    rw [orderedSplit_exp, orderedSplit_exp, orderedSplit_gram, inner_smul_right]
    change c * ⟪P (q x), P (q y)⟫_ℂ = c * ⟪q x, P (q y)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint, orderedCount_count,
      ite_eq_left rfl]
  exact DFunLike.congr_fun hOp v

end QG.Scalar.Scattering
