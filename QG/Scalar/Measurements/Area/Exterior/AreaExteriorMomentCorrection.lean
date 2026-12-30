import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite

/-! The finite exterior moment correction on a strictly positive radial band. -/

noncomputable section
open Filter Function MeasureTheory Metric Polynomial Set
open scoped ContDiff Topology BigOperators Matrix

namespace QG.Scalar.Laboratory

/-- The weight obtained by integrating the inverse radial power by parts. -/
def areaExteriorMomentWeight {n : ℕ} (i : Fin n) (x : ℝ) : ℝ :=
  ((i.val+1 : ℕ) : ℝ) * (x⁻¹)^(i.val+2)

private theorem weight_smoothAt {n : ℕ} (i : Fin n) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (areaExteriorMomentWeight i) x :=
  contDiffAt_const.mul ((contDiffAt_id.inv hx).pow _)

private theorem weight_independent_on {n : ℕ} {a b : ℝ} (hab : a < b)
    (z : Fin n → ℝ) (h : ∀ x ∈ Ioo a b, ∑ i, z i * areaExteriorMomentWeight i x = 0) : z = 0 := by
  let p : ℝ[X] := ∑ i : Fin n, monomial (i.val+2) (z i * ((i.val+1 : ℕ) : ℝ))
  have hRoots : (fun x : ℝ => x⁻¹) '' Ioo a b ⊆ {y | IsRoot p y} := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [mem_ofPred_eq, p, IsRoot, eval_finsetSum, eval_monomial, areaExteriorMomentWeight, mul_assoc] using h x hx
  have hp := eq_zero_of_infinite_isRoot p
    (((Set.Ioo_infinite hab).image inv_injective.injOn).mono hRoots)
  ext i
  have hCoeff := congrArg (fun p : ℝ[X] => p.coeff (i.val+2)) hp
  rw [show p.coeff (i.val+2) = z i * ((i.val+1 : ℕ) : ℝ) from ?_, coeff_zero] at hCoeff
  · exact (mul_eq_zero.mp hCoeff).resolve_right (by positivity)
  · simp only [p, finsetSum_coeff, coeff_monomial, Nat.add_right_cancel_iff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [show j.val ≠ i.val from fun h => hj (Fin.ext h)]
    · simp

private theorem compact_mul_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ g x) : ContDiff ℝ ∞ (fun x => f x * g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.mul (hg x hx)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (show x ∈ (tsupport f)ᶜ from hx)] with y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport f from hy), zero_mul]

private theorem gram_invertible {n : ℕ} {a b : ℝ} (hab : a < b)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : ∀ x ∈ tsupport φ, x ≠ 0) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφpos : ∀ x ∈ Ioo a b, 0 < φ x) :
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, φ x * areaExteriorMomentWeight i x * areaExteriorMomentWeight j x
    Function.Bijective (Matrix.mulVecLin G) := by
  intro G
  have hInt (i j : Fin n) : Integrable (fun x => φ x * areaExteriorMomentWeight i x * areaExteriorMomentWeight j x) := by
    have hDiff : ContDiff ℝ ∞ (fun x => φ x * (areaExteriorMomentWeight i x * areaExteriorMomentWeight j x)) :=
      compact_mul_smooth hφ fun x hx => (weight_smoothAt i (hs x hx)).mul (weight_smoothAt j (hs x hx))
    simpa only [← mul_assoc] using hDiff.continuous.integrable_of_hasCompactSupport
      (hc.mul_right (f' := fun x => areaExteriorMomentWeight i x * areaExteriorMomentWeight j x))
  suffices h : Function.Injective (Matrix.mulVecLin G) from
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  refine (LinearMap.ker_eq_bot.mp ?_)
  rw [Submodule.eq_bot_iff]
  intro z hz
  have hz' : G *ᵥ z = 0 := hz
  have h0 : (∫ x, φ x * (∑ i, z i * areaExteriorMomentWeight i x)^2) = 0 := by
    have hEq (x : ℝ) : φ x * (∑ i, z i * areaExteriorMomentWeight i x)^2 =
        ∑ i, ∑ j, (z i*z j)*(φ x * areaExteriorMomentWeight i x * areaExteriorMomentWeight j x) := by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hEq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => (hInt i j).const_mul _)]
    simp_rw [integral_finsetSum _ fun j _ => (hInt _ j).const_mul _, integral_const_mul]
    suffices ∑ i, z i * (G *ᵥ z) i = 0 by
      convert this using 1
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change z i * z j * G i j = z i * (G i j * z j)
      ring
    simp [hz']
  apply weight_independent_on hab z
  intro x hx
  by_contra hNe
  let F := fun x => φ x * (∑ i, z i * areaExteriorMomentWeight i x)^2
  have hFS : ContDiff ℝ ∞ F := by
    apply compact_mul_smooth hφ
    intro x hx
    exact (ContDiffAt.sum fun i _ => contDiffAt_const.mul (weight_smoothAt i (hs x hx))).pow 2
  have hPos : ∀ x, 0 ≤ F x := fun x => mul_nonneg (hφ0 x) (sq_nonneg _)
  have hNonzero : F x ≠ 0 := (mul_pos (hφpos x hx) (sq_pos_of_ne_zero hNe)).ne'
  exact (hFS.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hc.mul_right (f' := fun x => (∑ i, z i * areaExteriorMomentWeight i x)^2)) hPos hNonzero).ne' h0

/-- A single real linear choice on the finite interval of requested
moments works for every angular coefficient. Its smooth output has
compact support in the prescribed exterior radial band. -/
theorem areaExteriorMoment_rightInverse {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      ∀ m, ContDiff ℝ ∞ (T m) ∧ HasCompactSupport (T m) ∧
        tsupport (T m) ⊆ Ioo a b ∧
        ∀ i, (∫ x, areaExteriorMomentWeight i x * T m x) = m i := by
  let c := (a+b)/2
  let r := (b-a)/4
  have hr : 0 < r := by dsimp only [r]; linarith
  let β : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hBand : tsupport (β : ℝ → ℝ) ⊆ Ioo a b := by
    rw [β.tsupport_eq]
    intro x hx
    have h := (abs_le.mp (show |x-c| ≤ r from (Real.dist_eq x c) ▸ hx))
    dsimp only [c,r] at h
    exact ⟨by linarith only [h.1,hab], by linarith only [h.2,hab]⟩
  have hNoZero {x : ℝ} (hx : x ∈ tsupport (β : ℝ → ℝ)) := (ha.trans (hBand hx).1).ne'
  have hPos (x : ℝ) (hx : x ∈ Ioo (c-r) (c+r)) : 0 < β x := by
    apply β.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ x, β x * areaExteriorMomentWeight i x * areaExteriorMomentWeight j x
  have hG : Function.Bijective (Matrix.mulVecLin G) :=
    gram_invertible (by linarith only [hr]) β.contDiff β.hasCompactSupport
      (fun _ h => hNoZero h) β.nonneg' hPos
  let E := LinearEquiv.ofBijective (Matrix.mulVecLin G) hG
  let R : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun z x => β x * ∑ i, z i * areaExteriorMomentWeight i x
      map_add' := fun z w => by ext x; simp [add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a z => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  refine ⟨R.comp E.symm.toLinearMap, fun m => ?_⟩
  let z := E.symm m
  have hR : ContDiff ℝ ∞ (R z) := compact_mul_smooth β.contDiff fun x hx =>
    ContDiffAt.sum fun i _ => contDiffAt_const.mul (weight_smoothAt i (hNoZero hx))
  refine ⟨hR, β.hasCompactSupport.mul_right, (tsupport_mul_subset_left (f := (β : ℝ → ℝ))).trans hBand, fun i => ?_⟩
  change (∫ x, areaExteriorMomentWeight i x * (β x * ∑ j, z j * areaExteriorMomentWeight j x)) = _
  have hInt (j : Fin n) : Integrable (fun x => z j * (β x * (areaExteriorMomentWeight i x * areaExteriorMomentWeight j x))) :=
    ((compact_mul_smooth β.contDiff (fun x hx =>
      (weight_smoothAt i (hNoZero hx)).mul (weight_smoothAt j (hNoZero hx)))).continuous.integrable_of_hasCompactSupport
      β.hasCompactSupport.mul_right).const_mul _
  simp_rw [Finset.mul_sum]
  have hEq (x : ℝ) : ∑ j, areaExteriorMomentWeight i x * (β x * (z j * areaExteriorMomentWeight j x)) =
      ∑ j, z j * (β x * (areaExteriorMomentWeight i x * areaExteriorMomentWeight j x)) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hEq, integral_finsetSum _ fun j _ => hInt j, integral_const_mul, ← mul_assoc]
  change (∑ j, z j * G i j) = _
  rw [show (∑ j, z j * G i j) = (G *ᵥ z) i by simp_rw [Matrix.mulVec, dotProduct, mul_comm]]
  exact congrFun (E.apply_symm_apply m) i


private def invRadial {n : ℕ} (i : Fin n) (x : ℝ) : ℝ :=
  (x⁻¹) ^ (i.val + 1)

private theorem invRadial_hasDerivAt {n : ℕ} (i : Fin n) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (invRadial i) (-areaExteriorMomentWeight i x) x := by
  have h : HasDerivAt (invRadial i)
      ((↑(i.val + 1) : ℝ) * (x⁻¹) ^ (i.val + 1 - 1) * (-1 / x ^ 2)) x :=
    ((hasDerivAt_id' x).inv hx).pow _
  convert h using 1
  simp only [areaExteriorMomentWeight, Nat.add_sub_cancel, div_eq_mul_inv,
    ← inv_pow, pow_add]
  ring

private theorem moment_parts {n : ℕ} (i : Fin n) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) :
    Integrable (fun x => invRadial i x * deriv f x) ∧
    Integrable (fun x => areaExteriorMomentWeight i x * f x) ∧
    (∫ x in Ioi 0, invRadial i x * deriv f x) =
      ∫ x, areaExteriorMomentWeight i x * f x := by
  have hdf : ContDiff ℝ ∞ (deriv f) := ContDiff.deriv' (n := ∞) (by simpa using hf)
  have hds : tsupport (deriv f) ⊆ Ioi 0 := tsupport_deriv_subset.trans hs
  have hA : Integrable (fun x => deriv f x * invRadial i x) :=
    (compact_mul_smooth hdf (fun x hx =>
      (contDiffAt_id.inv (hds hx).ne').pow _)).continuous.integrable_of_hasCompactSupport
      hc.deriv.mul_right
  have hB : Integrable (fun x => f x * areaExteriorMomentWeight i x) :=
    (compact_mul_smooth hf (fun x hx =>
      weight_smoothAt i (hs hx).ne')).continuous.integrable_of_hasCompactSupport hc.mul_right
  have hC : Integrable (fun x => f x * invRadial i x) :=
    (compact_mul_smooth hf (fun x hx =>
      (contDiffAt_id.inv (hs hx).ne').pow _)).continuous.integrable_of_hasCompactSupport
      hc.mul_right
  have hd (x : ℝ) : HasDerivAt (fun x => f x * invRadial i x)
      (deriv f x * invRadial i x - f x * areaExteriorMomentWeight i x) x := by
    by_cases hx : x ∈ tsupport f
    · simpa only [mul_neg, sub_eq_add_neg] using
        ((hf.differentiable (by simp) x).hasDerivAt.fun_mul (invRadial_hasDerivAt i (hs hx).ne'))
    · have hd0 : deriv f x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (tsupport_deriv_subset h))
      rw [hd0, image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul, sub_zero]
      exact HasDerivAt.of_notMem_tsupport (fun h => hx (tsupport_mul_subset_left h))
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (hA.sub hB) hC
  rw [integral_sub hA hB, sub_eq_zero] at h0
  refine ⟨by simpa only [mul_comm] using hA, by simpa only [mul_comm] using hB, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hds h))))]
  simpa only [mul_comm] using h0

private theorem momentCorrection_uniform {n : ℕ}
    (T : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ))
    (hs : ∀ m, ContDiff ℝ ∞ (T m)) (hc : ∀ m, HasCompactSupport (T m))
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, ‖iteratedDeriv k (T m) x‖ ≤ C * ‖m‖ := by
  let basis (i : Fin n) := T (Pi.single i (1 : ℝ))
  have hK (i : Fin n) : HasCompactSupport (iteratedDeriv k (basis i)) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hc (Pi.single i 1)
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  have hC (i : Fin n) : Continuous (iteratedDeriv k (basis i)) :=
    (hs _).continuous_iteratedDeriv k (by simp)
  choose M hM using fun i => (hK i).exists_bound_of_continuous (hC i)
  refine ⟨∑ i, max 0 (M i), Finset.sum_nonneg (fun _ _ => le_max_left _ _), fun m x => ?_⟩
  have he : T m = ∑ i, m i • basis i := by
    have hm : (∑ i, Pi.single i (m i)) = m := by ext j; simp
    conv_lhs => rw [← hm]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    congr 1
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  have hDer : iteratedDeriv k (T m) x = ∑ i, m i • iteratedDeriv k (basis i) x := by
    rw [he, iteratedDeriv_sum (f := fun i => m i • basis i) (fun i _ => ((hs _).const_smul (m i)).contDiffAt.of_le (by simp))]
    exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_const_smul_field (m i) (basis i))
  rw [hDer, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul ((hM i x).trans (le_max_right _ _)) (norm_le_pi_norm m i)
    (norm_nonneg _) (le_max_left _ _)

/-- The exterior right inverse has uniform radial derivative bounds
for every fixed order. The constants do not depend on the angular coefficient. -/
theorem areaExteriorMoment_boundedRightInverse {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      (∀ m, ContDiff ℝ ∞ (T m) ∧ HasCompactSupport (T m) ∧ tsupport (T m) ⊆ Ioo a b ∧
        ∀ i, (∫ x, areaExteriorMomentWeight i x * T m x) = m i) ∧
      ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ m x, ‖iteratedDeriv k (T m) x‖ ≤ C * ‖m‖ := by
  obtain ⟨T, hT⟩ := areaExteriorMoment_rightInverse ha hab n
  exact ⟨T, hT, momentCorrection_uniform T (fun m => (hT m).1) (fun m => (hT m).2.1)⟩

/-- A single correction on the prescribed exterior band cancels all
inverse-power derivative moments through order `n` for any profile
whose original compact support stays in the positive half-line. -/
theorem areaExteriorMoment_cancel {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo a b ∧
      ∀ i : Fin n, (∫ x in Ioi 0, (x⁻¹) ^ (i.val + 1) * deriv (f + g) x) = 0 := by
  obtain ⟨T, hT⟩ := areaExteriorMoment_rightInverse ha hab n
  let m : Fin n → ℝ := fun i => -(∫ x, areaExteriorMomentWeight i x * f x)
  obtain ⟨hg, hgK, hgS, hgM⟩ := hT m
  have hS : tsupport (T m) ⊆ Ioi 0 := fun _ hx => ha.trans (hgS hx).1
  refine ⟨T m, hg, hgK, hgS, fun i => ?_⟩
  have hSum : tsupport (f + T m) ⊆ Ioi 0 :=
    (tsupport_add f (T m)).trans (union_subset hs hS)
  change (∫ x in Ioi 0, invRadial i x * deriv (f + T m) x) = 0
  have hEq := (moment_parts i (f := f + T m) (show ContDiff ℝ ∞ (f + T m) from hf.add hg)
    (hc.add hgK) hSum).2.2
  rw [hEq]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add (moment_parts i hf hc hs).2.1 (moment_parts i hg hgK hS).2.1, hgM]
  exact add_neg_cancel _

end QG.Scalar.Laboratory
