import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair

/-! A physical weighted energy comparison for the two radial momenta. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)

open private radial_weighted_momentum_data from QG.Scalar.Geometry.Radial.Mesh.RadialMomentumPair
open private radial_integral_sq_eq_lpNorm from QG.Scalar.Geometry.Radial.Evolution.RadialConformalMass
open private longitudinal_sub from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance

private theorem radialLongitudinal_memLp {Y : Vector3}
    (hy : ∀ i j : Axis, MemLp (partialD (Y i) j) 2 volume) (i j : Axis) :
    MemLp (fun x => radialLongitudinal Y x i j) 2 volume := by
  let F := ∑ k : Axis, partialD (Y k) k
  have hF : MemLp F 2 volume := memLp_finsetSum' _ fun k _ => hy k k
  have hd := ((hy i j).add (hy j i)).sub (hF.const_smul (2 / 3 * kr i j))
  convert hd using 1
  funext x
  simp [F, radialLongitudinal, Finset.sum_apply]

private theorem radial_momentum_source_abs {f g : Function3} (hf : MemLp f 6 volume)
    (hg : MemLp g (6/5) volume) :
    |∫ x, f x * g x| ≤ lpNorm f 6 volume * lpNorm g (6/5) volume := by
  let : ENNReal.HolderTriple 6 (6/5) 1 := by
    have h : Real.HolderTriple 6 (6/5) 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  exact (spatial_holder_pair hf hg).2

private theorem radial_product_integral_abs_le {f g : Function3}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, ‖f x‖ * ‖g x‖ ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  have h := (spatial_holder_pair hf.norm hg.norm).2
  rw [lpNorm_norm hf.aestronglyMeasurable, lpNorm_norm hg.aestronglyMeasurable,
    abs_of_nonneg (integral_nonneg fun x => mul_nonneg (norm_nonneg (f x)) (norm_nonneg (g x)))] at h
  exact h

/-- The change in the physical longitudinal field is controlled by the
L⁶ by L^(6/5) source pairing and the uniform change of the conformal
coefficient against the original physical L² momentum. -/
theorem regularSolve_radial_momentum_difference_le
    {q₀ q₁ : Amp} {a₀ a₁ : Aux} {ψ₀ ψ₁ : ℝ → ℝ}
    (hs₀ : regularSolve q₀ a₀ ψ₀) (hs₁ : regularSolve q₁ a₁ ψ₁)
    (hsc₀ : ScalarOnly (toEnergy units q₀)) (hsc₁ : ScalarOnly (toEnergy units q₁))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ x : Space3, |ψ₁ ‖x‖ ^ 4 - ψ₀ ‖x‖ ^ 4| ≤ ε)
    (S : Vector3)
    (hS : ∀ i x, S i x = velocity (toEnergy units q₁) sc x *
        partialD (position (toEnergy units q₁) sc) i x / 2 -
      velocity (toEnergy units q₀) sc x * partialD (position (toEnergy units q₀) sc) i x / 2)
    (hSL : ∀ i, MemLp (S i) (6/5) volume) :
    let Z := a₁.1.2 - a₀.1.2
    let P := radialLongitudinal Z
    let P₀ := radialLongitudinal a₀.1.2
    (∑ i, ∑ j, lpNorm (fun x => P x i j) 2 volume ^ 2) ≤
      2 * (∑ i, lpNorm (Z i) 6 volume * lpNorm (S i) (6/5) volume) +
      ε * ∑ i, ∑ j, lpNorm (fun x => P₀ x i j) 2 volume * lpNorm (fun x => P x i j) 2 volume := by
  intro Z P P₀
  let P₁ := radialLongitudinal a₁.1.2
  let u₀ (x : Space3) := ψ₀ ‖x‖ ^ 4
  let u₁ (x : Space3) := ψ₁ ‖x‖ ^ 4
  let A (x : Space3) := u₁ x • P₁ x - u₀ x • P₀ x
  have hY {q : Amp} {a : Aux} {ψ : ℝ → ℝ} (hs : regularSolve q a ψ) (i : Axis) :
      ContDiff ℝ 1 (a.1.2 i) ∧ MemLp (a.1.2 i) 6 volume ∧
        ∀ j : Axis, MemLp (partialD (a.1.2 i) j) 2 volume := by
    have hi : a.1.2 i ∈ auxFields a := auxiliarySlot_mem a (false, some i)
    exact ⟨(hs.2.1.regular _ hi).1 1, hs.2.1.dirichlet _ hi, (hs.2.1.regular _ hi).2.2⟩
  have hZd (i : Axis) : MemLp (Z i) 6 volume := (hY hs₁ i).2.1.sub (hY hs₀ i).2.1
  have hG (i j : Axis) : MemLp (partialD (Z i) j) 2 volume := by
    have he : partialD (Z i) j = partialD (a₁.1.2 i) j - partialD (a₀.1.2 i) j := by
      funext x
      simp only [Z, Pi.sub_apply, partialD, fderiv_sub
        ((hY hs₁ i).1.differentiable one_ne_zero x)
        ((hY hs₀ i).1.differentiable one_ne_zero x), sub_apply]
    rw [he]
    exact ((hY hs₁ i).2.2 j).sub ((hY hs₀ i).2.2 j)
  have hP (i j : Axis) : MemLp (fun x => P x i j) 2 volume := radialLongitudinal_memLp hG i j
  have hP₀ (i j : Axis) : MemLp (fun x => P₀ x i j) 2 volume :=
    radialLongitudinal_memLp (fun k l => (hY hs₀ k).2.2 l) i j
  have hAm (i j : Axis) : MemLp (fun x => A x i j) 2 volume :=
    ((radial_weighted_momentum_data hs₁ hsc₁).2.1 i j).sub
      ((radial_weighted_momentum_data hs₀ hsc₀).2.1 i j)
  have hA (x : Space3) : A x = u₁ x • P x + (u₁ x - u₀ x) • P₀ x := by
    have he : P = P₁ - P₀ :=
      longitudinal_sub (fun k => (hY hs₁ k).1.differentiable one_ne_zero)
        (fun k => (hY hs₀ k).1.differentiable one_ne_zero)
    rw [he]
    change u₁ x • P₁ x - u₀ x • P₀ x =
      u₁ x • (P₁ x - P₀ x) + (u₁ x - u₀ x) • P₀ x
    rw [smul_sub, sub_smul]
    abel
  let F (i j : Axis) (x : Space3) := P x i j ^ 2
  let E (i j : Axis) (x : Space3) := ‖P₀ x i j‖ * ‖P x i j‖
  let D (i j : Axis) (x : Space3) := A x i j * P x i j
  have hpoint (i j : Axis) (x : Space3) : F i j x ≤ D i j x + ε * E i j x := by
    have hu : 1 ≤ u₁ x := one_le_pow₀ (regularSolve_conformal_ge_one hs₁ x)
    have hsq : P x i j ^ 2 ≤ u₁ x * P x i j ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (sq_nonneg (P x i j))
    have habs : |(u₁ x - u₀ x) * P₀ x i j * P x i j| ≤ ε * E i j x := by
      rw [abs_mul, abs_mul, ← Real.norm_eq_abs (P₀ x i j), ← Real.norm_eq_abs (P x i j)]
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (hclose x) (norm_nonneg _)))
        (norm_nonneg _)).trans_eq (by simp [E, mul_assoc])
    have hneg := (neg_abs_le ((u₁ x - u₀ x) * P₀ x i j * P x i j)).trans'
      (neg_le_neg habs)
    simp only [F, D, hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [hsq, hneg]
  have hF (i j : Axis) : Integrable (F i j) :=
    (memLp_two_iff_integrable_sq (hP i j).aestronglyMeasurable).mp (hP i j)
  have hE (i j : Axis) : Integrable (E i j) := (hP₀ i j).norm.integrable_mul (hP i j).norm
  have hD (i j : Axis) : Integrable (D i j) := (hAm i j).integrable_mul (hP i j)
  have hI (i j : Axis) : (∫ x, F i j x) ≤ (∫ x, D i j x) + ε * ∫ x, E i j x := by
    have ha : Integrable (fun x => D i j x + ε * E i j x) := (hD i j).add ((hE i j).const_mul ε)
    have hm := integral_mono (hF i j) ha (hpoint i j)
    rw [integral_add (hD i j) ((hE i j).const_mul ε), integral_const_mul] at hm
    exact hm
  have hIntegral : (∑ i, ∑ j, ∫ x, D i j x) = ∫ x, dot3 (A x) (P x) := by
    change (∑ i, ∑ j, ∫ x, D i j x) = ∫ x, ∑ i, ∑ j, D i j x
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hD i j))]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ (fun j _ => hD i j)).symm
  have hS' (i : Axis) : MemLp (fun x => velocity (toEnergy units q₁) sc x *
        partialD (position (toEnergy units q₁) sc) i x / 2 -
      velocity (toEnergy units q₀) sc x *
        partialD (position (toEnergy units q₀) sc) i x / 2) (6/5) volume :=
    funext (hS i) ▸ hSL i
  have hEq : (∫ x, dot3 (A x) (P x)) = -2 * ∑ i, ∫ x, Z i x * S i x := by
    simp_rw [hS]
    exact regularSolve_radial_momentum_difference_pair hs₀ hs₁ hsc₀ hsc₁ hS'
  calc
    _ = ∑ i, ∑ j, ∫ x, F i j x := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (radial_integral_sq_eq_lpNorm (hP i j)).symm
    _ ≤ ∑ i, ∑ j, ((∫ x, D i j x) + ε * ∫ x, E i j x) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hI i j
    _ = -2 * (∑ i, ∫ x, Z i x * S i x) + ε * ∑ i, ∑ j, ∫ x, E i j x := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hIntegral, hEq]
    _ ≤ _ := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => radial_product_integral_abs_le (hP₀ i j) (hP i j)) hε)
      rw [neg_mul, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (radial_momentum_source_abs (hZd i) (hSL i))

end QG.Scalar.Geometry
