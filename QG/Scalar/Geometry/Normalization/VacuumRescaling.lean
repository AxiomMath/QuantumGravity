import QG.Scalar.Geometry.Normalization.VacuumQuarticJets

/-! The affine spatial rescaling used for the vacuum gradient bound. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- Cubic Taylor formula with a quartic segment remainder. -/
theorem cubic_taylor_segment_remainder {h : Function3} (hh : ContDiff ℝ 4 h)
    (z v : Space3) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      h (z + v) = h z + iteratedFDeriv ℝ 1 h z (fun _ => v) +
        iteratedFDeriv ℝ 2 h z (fun _ => v) / 2 +
        iteratedFDeriv ℝ 3 h z (fun _ => v) / 6 +
        iteratedFDeriv ℝ 4 h (z + t • v) (fun _ => v) / 24 := by
  let f : ℝ → ℝ := fun t => h (z + t • v)
  have hf : ContDiff ℝ 4 f :=
    hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hjet (k : ℕ) (hk : k ≤ (4 : ℕ∞ω)) :
      iteratedDeriv k f 0 = iteratedFDeriv ℝ k h z (fun _ => v) := by
    simpa only [f, zero_smul, add_zero] using iteratedDeriv_affineLine hh hk z v 0
  have hd (k : ℕ) (hk : k ≤ (4 : ℕ∞ω)) :
      iteratedDerivWithin k f (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hf.contDiffAt.of_le hk) left_mem_uIcc
  have hp : taylorWithinEval f 3 (uIcc (0 : ℝ) 1) 0 1 =
      h z + iteratedFDeriv ℝ 1 h z (fun _ => v) +
        iteratedFDeriv ℝ 2 h z (fun _ => v) / 2 +
        iteratedFDeriv ℝ 3 h z (fun _ => v) / 6 := by
    rw [taylorWithinEval_succ f 2, hd 3 (by decide), hjet 3 (by decide)]
    rw [taylorWithinEval_succ f 1, hd 2 (by decide), hjet 2 (by decide)]
    rw [taylorWithinEval_succ f 0, hd 1 (by decide), hjet 1 (by decide)]
    norm_num [f, Nat.factorial, smul_eq_mul]
    ring
  obtain ⟨t, ht, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) (show (0 : ℝ) ≠ 1 from zero_ne_one) hf.contDiffOn
  have hseg : t ∈ Ioo (0 : ℝ) 1 := by rwa [uIoo_of_le zero_le_one] at ht
  refine ⟨t, hseg, ?_⟩
  rw [hp, iteratedDeriv_affineLine hh (k := 4) (by decide) z v t] at hEq
  norm_num [Nat.factorial] at hEq
  simpa [f] using (sub_eq_iff_eq_add'.mp hEq)

private theorem partialD_affine_scale {h : Function3} (hh : Differentiable ℝ h)
    (z : Space3) (r : ℝ) (i : Axis) :
    partialD (fun y => h (z + r • y)) i = fun y => r * partialD h i (z + r • y) := by
  funext y
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hL : HasFDerivAt (fun x : Space3 => z + r • x) L y := L.hasFDerivAt.const_add z
  have hd := (hh (z + r • y)).hasFDerivAt.comp y hL
  change fderiv ℝ (fun y => h (z + r • y)) y (axis i) =
    r * (fderiv ℝ h (z + r • y)) (axis i)
  rw [show (fun y => h (z + r • y)) = h ∘ (fun y => z + r • y) from rfl, hd.fderiv]
  simp [L, smul_eq_mul]

/-- Exact componentwise gradient and Laplacian scalings. -/
theorem vacuum_rescale_partials {h : Function3} (hh : ContDiff ℝ 2 h)
    (z : Space3) (r s : ℝ) :
    let H : Function3 := fun y => s * h (z + r • y)
    (∀ i y, partialD H i y = s * r * partialD h i (z + r • y)) ∧
      (∀ y, grad2 H y = s * r^2 * grad2 h (z + r • y)) := by
  let H : Function3 := fun y => s * h (z + r • y)
  have hd := hh.differentiable (by decide)
  have h₁ (i : Axis) : partialD H i = fun y => s * r * partialD h i (z + r • y) := by
    unfold H
    rw [partialD_scale, partialD_affine_scale hd]
    funext y
    ring
  refine ⟨fun i y => congrFun (h₁ i) y, fun y => ?_⟩
  have h₂ (i : Axis) :
      partialD (partialD H i) i y = s * r^2 * partialD (partialD h i) i (z + r • y) := by
    rw [h₁ i, partialD_scale,
      partialD_affine_scale ((partialD_smooth (m := 1) hh i).differentiable one_ne_zero)]
    ring
  change grad2 H y = _
  unfold grad2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h₂ i

/-- The scalar vacuum polynomial is invariant under the rescaling
used for positive-point normalization. -/
theorem vacuum_rescale_polynomial {h : Function3} (hh : ContDiff ℝ 2 h)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (z : Space3) (r s : ℝ) :
    let H : Function3 := fun y => s * h (z + r • y)
    ∀ y, 3 * (∑ i, (partialD H i y)^2) - 4 * H y * grad2 H y = 0 := by
  intro H y
  have h₁ (i : Axis) : partialD H i y = s * r * partialD h i (z + r • y) :=
    (vacuum_rescale_partials hh z r s).1 i y
  have h₂ : grad2 H y = s * r^2 * grad2 h (z + r • y) :=
    (vacuum_rescale_partials hh z r s).2 y
  change 3 * (∑ i, (partialD H i y)^2) - 4 * (s * h (z + r • y)) * grad2 H y = 0
  rw [h₂]
  simp only [h₁, mul_pow, ← Finset.mul_sum]
  linear_combination (s * r)^2 * he (z + r • y)

/-- The fourth Fréchet derivative on a rescaled profile has the
expected operator-norm scaling. -/
theorem vacuum_rescale_fourth_norm {h : Function3} (hh : ContDiff ℝ 4 h)
    (z : Space3) (r s : ℝ) (y : Space3) :
    ‖iteratedFDeriv ℝ 4 (fun x => s * h (z + r • x)) y‖ =
      ‖s * r^4‖ * ‖iteratedFDeriv ℝ 4 h (z + r • y)‖ := by
  let L : Space3 →L[ℝ] Space3 := r • ContinuousLinearMap.id ℝ Space3
  have hs : ContDiff ℝ 4 (fun x => h (z + x)) := hh.comp (contDiff_const.add contDiff_id)
  have hComp : ContDiff ℝ 4 ((fun x => h (z + x)) ∘ L) := hs.comp L.contDiff
  have hDer : iteratedFDeriv ℝ 4 (fun x => s * h (z + r • x)) y =
      (s * r^4) • iteratedFDeriv ℝ 4 h (z + r • y) := by
    change iteratedFDeriv ℝ 4 (s • ((fun x => h (z + x)) ∘ L)) y = _
    rw [iteratedFDeriv_const_smul_apply hComp.contDiffAt, L.iteratedFDeriv_comp_right hs y
      (i := 4) (by decide), iteratedFDeriv_comp_add_left]
    ext m
    simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change s • iteratedFDeriv ℝ 4 h (z + r • y) (fun i => r • m i) =
      (s * r^4) • iteratedFDeriv ℝ 4 h (z + r • y) m
    rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]
  rw [hDer, norm_smul]

end QG.Scalar.Geometry
