import QG.Scalar.Scattering.Collision.Angular.Edge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Logarithmic derivatives of the exact signed moving edge. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private def quadraticStep (A : CollisionData) (a b c v x : ℝ) : ℝ :=
  A.χ (v * Real.exp (a*x^2+b*x+c))

private theorem contDiff_quadraticStep (A : CollisionData) (a b c v : ℝ) (k : ℕ) :
    ContDiff ℝ k (quadraticStep A a b c v) := by
  exact (A.smooth k).comp (by fun_prop)

private theorem iteratedDeriv_quadraticStep_zero (A : CollisionData) {a b c v x : ℝ}
    {k : ℕ} (hk : 0 < k)
    (h : v * Real.exp (a*x^2+b*x+c) < 1 ∨ 2 < v * Real.exp (a*x^2+b*x+c)) :
    iteratedDeriv k (quadraticStep A a b c v) x = 0 := by
  have hcts : ContinuousAt (fun y => v * Real.exp (a*y^2+b*y+c)) x := by fun_prop
  rcases h with h | h
  · have he : quadraticStep A a b c v =ᶠ[𝓝 x] fun _ => 0 :=
      hcts.eventually (Iio_mem_nhds h) |>.mono fun y hy => A.step.2.1 _ (le_of_lt hy)
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hk.ne']
  · have he : quadraticStep A a b c v =ᶠ[𝓝 x] fun _ => 1 :=
      hcts.eventually (Ioi_mem_nhds h) |>.mono fun y hy => A.step.2.2 _ (le_of_lt hy)
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, ite_eq_right hk.ne']

private abbrev EdgeParameters := ℝ × ℝ × ℝ

private def boundedQuadraticStep (A : CollisionData) (y : ℝ × EdgeParameters) : ℝ :=
  A.χ (Real.exp (y.2.1 + y.2.2.1*y.1 + y.2.2.2*y.1^2))

private theorem exists_iteratedDeriv_boundedQuadraticStep_le (A : CollisionData) (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ p : EdgeParameters, p.1 ∈ Icc 0 (Real.log 2) →
      |p.2.1| ≤ 1 → |p.2.2| ≤ 1 →
      |iteratedDeriv k (fun h => boundedQuadraticStep A (h,p)) 0| ≤ K := by
  let F := boundedQuadraticStep A
  let R : Set EdgeParameters :=
    Icc 0 (Real.log 2) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hR : IsCompact R := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF : ContDiff ℝ k F := (A.smooth k).comp (by fun_prop)
  let j : ℝ →L[ℝ] ℝ × EdgeParameters := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let G (p : EdgeParameters) : ℝ := ‖iteratedFDeriv ℝ k F (0,p)‖
  have hG : Continuous G :=
    ((hF.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨K, hK⟩ := hR.bddAbove_image hG.continuousOn
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro p hp hb ha
  let Fp : ℝ × EdgeParameters → ℝ := fun y => F (y+(0,p))
  have hFp : ContDiff ℝ k Fp := hF.comp (by fun_prop)
  have he : (fun h => boundedQuadraticStep A (h,p)) = Fp ∘ j := by
    funext h
    simp [Fp, F, j, Function.comp_apply]
  rw [he]
  rw [iteratedDeriv, j.iteratedFDeriv_comp_right hFp 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  change |iteratedFDeriv ℝ k (fun y => F (y+(0,p))) 0 (fun _ => j 1)| ≤ _
  rw [iteratedFDeriv_comp_add_right, zero_add, ← Real.norm_eq_abs]
  have hj : ‖j 1‖ = 1 := by simp [j, Prod.norm_def]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k F (0,p)‖ * ∏ _ : Fin k, ‖j 1‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = G p := by simp [G, hj]
    _ ≤ K := hK (mem_image_of_mem _ ⟨hp, abs_le.mp hb, abs_le.mp ha⟩)
    _ ≤ max K 1 := le_max_left _ _

private theorem exists_iteratedDeriv_quadraticStep_le (A : CollisionData) (k : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ a b c v x : ℝ,
      |iteratedDeriv k (quadraticStep A a b c v) x| ≤
        K * (1 + |2*a*x+b| + |a|)^k := by
  obtain ⟨K,hK,hBound⟩ := exists_iteratedDeriv_boundedQuadraticStep_le A k
  refine ⟨K,hK,?_⟩
  intro a b c v x
  let w := v * Real.exp (a*x^2+b*x+c)
  let L := 1 + |2*a*x+b| + |a|
  have hL : 1 ≤ L := by dsimp only [L]; linarith [abs_nonneg (2*a*x+b), abs_nonneg a]
  have hLp : 0 < L := zero_lt_one.trans_le hL
  by_cases hw : w ∈ Icc 1 2
  · have hwp : 0 < w := zero_lt_one.trans_le hw.1
    let p : EdgeParameters := (Real.log w, (2*a*x+b)/L, a/L^2)
    have hp : p.1 ∈ Icc 0 (Real.log 2) :=
      ⟨Real.log_nonneg hw.1, Real.log_le_log hwp hw.2⟩
    have hb : |p.2.1| ≤ 1 := by
      change |(2*a*x+b)/L| ≤ 1
      rw [abs_div, abs_of_pos hLp]
      apply (div_le_iff₀ hLp).mpr
      dsimp only [L]
      linarith [abs_nonneg a]
    have ha : |p.2.2| ≤ 1 := by
      change |a/L^2| ≤ 1
      rw [abs_div, abs_of_pos (sq_pos_of_pos hLp)]
      apply (div_le_iff₀ (sq_pos_of_pos hLp)).mpr
      have h : L ≤ L^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
      dsimp only [L] at h ⊢
      linarith [abs_nonneg (2*a*x+b)]
    let F : ℝ → ℝ := fun y => boundedQuadraticStep A (y,p)
    have hF : ContDiff ℝ k F := (A.smooth k).comp (by fun_prop)
    have hshift : (fun h => quadraticStep A a b c v (x+h)) = fun h => F (L*h) := by
      funext h
      have harg : p.1 + p.2.1*(L*h) + p.2.2*(L*h)^2 =
          Real.log w + ((2*a*x+b)*h+a*h^2) := by
        dsimp only [p]
        field_simp [hLp.ne']
        ring
      unfold quadraticStep F boundedQuadraticStep
      rw [harg, Real.exp_add (Real.log w), Real.exp_log hwp]
      have hpoly : a*(x+h)^2+b*(x+h)+c =
          (a*x^2+b*x+c) + ((2*a*x+b)*h+a*h^2) := by ring
      rw [hpoly, Real.exp_add, ← mul_assoc]
    have he := congrFun (congrArg (iteratedDeriv k) hshift) 0
    rw [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_mul hF] at he
    simp only [add_zero, mul_zero] at he
    rw [he, abs_mul, abs_of_nonneg (pow_nonneg hLp.le _)]
    exact (mul_le_mul_of_nonneg_left (hBound p hp hb ha) (pow_nonneg hLp.le _)).trans_eq (mul_comm _ _)
  · have hw' : w < 1 ∨ 2 < w := by
      by_cases h : 1 ≤ w
      · exact Or.inr (lt_of_not_ge (fun hr => hw ⟨h,hr⟩))
      · exact Or.inl (lt_of_not_ge h)
    by_cases hk : k = 0
    · subst k
      simp only [iteratedDeriv_zero, pow_zero, mul_one]
      exact (abs_le.mpr ⟨by linarith [(step_bounds A w).1], (step_bounds A w).2⟩).trans hK
    · rw [iteratedDeriv_quadraticStep_zero A (Nat.pos_of_ne_zero hk) hw', abs_zero]
      positivity

private theorem edgeQ_exp_eq_steps (A : CollisionData) (v : ℝ) :
    (fun x => edgeQ A.χ (Real.exp x) v) =
      fun x => 2 * quadraticStep A 1 0 0 v x - quadraticStep A 2 1 (-chiConstant A.χ) v x := by
  funext x
  rw [edgeQ, one_div, Real.log_inv, Real.log_exp]
  simp only [quadraticStep, one_mul, zero_mul, add_zero]
  congr 2 <;> rw [div_eq_mul_inv, ← Real.exp_neg] <;> congr 2 <;> ring

/-- The signed edge is smooth on the entire logarithmic mass axis at fixed
shape. The degree of the logarithmic loss is the differentiation order. -/
theorem exists_iteratedDeriv_edgeQ_exp_le (A : CollisionData) (k : ℕ) :
    (∀ v : ℝ, ContDiff ℝ k (fun x => edgeQ A.χ (Real.exp x) v)) ∧
    ∃ C ≥ (0 : ℝ), ∀ x v : ℝ,
      |iteratedDeriv k (fun y => edgeQ A.χ (Real.exp y) v) x| ≤ C * (1+|x|)^k := by
  constructor
  · intro v
    rw [edgeQ_exp_eq_steps]
    exact (contDiff_const.mul (contDiff_quadraticStep A _ _ _ _ _)).sub
      (contDiff_quadraticStep A _ _ _ _ _)
  obtain ⟨K,hK,hStep⟩ := exists_iteratedDeriv_quadraticStep_le A k
  refine ⟨3*K*4^k, by positivity, ?_⟩
  intro x v
  let f := quadraticStep A 1 0 0 v
  let g := quadraticStep A 2 1 (-chiConstant A.χ) v
  have hf : ContDiff ℝ k f := contDiff_quadraticStep A _ _ _ _ _
  have hg : ContDiff ℝ k g := contDiff_quadraticStep A _ _ _ _ _
  have hpoly (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 1) :
      1 + |2*a*x+b| + |a| ≤ 4*(1+|x|) := by
    have hs : |2*a*x+b| ≤ 4*|x|+1 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hb)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    linarith
  have hf' : |iteratedDeriv k f x| ≤ K * (4*(1+|x|))^k :=
    (hStep 1 0 0 v x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hpoly 1 0 (by norm_num) (by norm_num)) k)
      (zero_le_one.trans hK))
  have hg' : |iteratedDeriv k g x| ≤ K * (4*(1+|x|))^k :=
    (hStep 2 1 (-chiConstant A.χ) v x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hpoly 2 1 (by norm_num) (by norm_num)) k)
      (zero_le_one.trans hK))
  rw [edgeQ_exp_eq_steps]
  change |iteratedDeriv k ((fun y => (2 : ℝ)*f y) - g) x| ≤ _
  rw [iteratedDeriv_sub (contDiff_const.mul hf).contDiffAt hg.contDiffAt]
  change |iteratedDeriv k (fun y => 2 * f y) x - _| ≤ _
  rw [iteratedDeriv_const_mul_field, abs_sub_comm]
  calc
    _ ≤ |iteratedDeriv k g x| + |2 * iteratedDeriv k f x| := by
      simpa [sub_eq_add_neg] using abs_add_le (iteratedDeriv k g x) (-(2 * iteratedDeriv k f x))
    _ ≤ K * (4*(1+|x|))^k + 2 * (K * (4*(1+|x|))^k) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add hg' (mul_le_mul_of_nonneg_left hf' (by norm_num))
    _ = _ := by rw [mul_pow]; ring

/-- Positive-order derivatives of the signed edge are supported on the two
closed transition bands, with the directions and their measures unchanged. -/
theorem iteratedDeriv_edgeQ_exp_eq_zero (A : CollisionData) {x v : ℝ}
    {k : ℕ} (hk : 0 < k) (hl : v ∉ Icc (edgeLong (Real.exp x)) (2*edgeLong (Real.exp x)))
    (hs : v ∉ Icc (edgeShort A (Real.exp x)) (2*edgeShort A (Real.exp x))) :
    iteratedDeriv k (fun y => edgeQ A.χ (Real.exp y) v) x = 0 := by
  let f := quadraticStep A 1 0 0 v
  let g := quadraticStep A 2 1 (-chiConstant A.χ) v
  have hf : ContDiff ℝ k f := contDiff_quadraticStep A _ _ _ _ _
  have hg : ContDiff ℝ k g := contDiff_quadraticStep A _ _ _ _ _
  have hLong : edgeLong (Real.exp x) = (Real.exp (1*x^2+0*x+0))⁻¹ := by
    rw [edgeLong, one_div, Real.log_inv, Real.log_exp, ← Real.exp_neg]
    congr 1
    ring
  have hShort : edgeShort A (Real.exp x) = (Real.exp (2*x^2+1*x-chiConstant A.χ))⁻¹ := by
    rw [edgeShort, one_div, Real.log_inv, Real.log_exp, ← Real.exp_neg]
    congr 1
    ring
  have hband {e : ℝ} (he : 0 < e) (hb : v ∉ Icc e⁻¹ (2*e⁻¹)) :
      v * e < 1 ∨ 2 < v * e := by
    have h : v < e⁻¹ ∨ 2*e⁻¹ < v := by
      by_cases h : e⁻¹ ≤ v
      · exact Or.inr (lt_of_not_ge (fun hr => hb ⟨h,hr⟩))
      · exact Or.inl (lt_of_not_ge h)
    rcases h with h | h
    · exact Or.inl ((mul_lt_mul_of_pos_right h he).trans_eq (inv_mul_cancel₀ he.ne'))
    · exact Or.inr ((show 2 = (2*e⁻¹)*e by rw [mul_assoc, inv_mul_cancel₀ he.ne', mul_one]).trans_lt
        (mul_lt_mul_of_pos_right h he))
  have hf₀ : iteratedDeriv k f x = 0 :=
    iteratedDeriv_quadraticStep_zero A hk (hband (Real.exp_pos _) (hLong ▸ hl))
  have hg₀ : iteratedDeriv k g x = 0 :=
    iteratedDeriv_quadraticStep_zero A hk (hband (Real.exp_pos _) (hShort ▸ hs))
  rw [edgeQ_exp_eq_steps]
  change iteratedDeriv k ((fun y => (2 : ℝ)*f y) - g) x = _
  rw [iteratedDeriv_sub (contDiff_const.mul hf).contDiffAt hg.contDiffAt]
  change iteratedDeriv k (fun y => 2 * f y) x - _ = _
  rw [iteratedDeriv_const_mul_field, hf₀, hg₀, mul_zero, sub_zero]

/-- In the exact pair kernel the interpolating factor absorbs the hard case
split in the signed edge. This equality also holds at the cutoff value. -/
theorem zeta_mul_signed_edge_eq (A : CollisionData) (w v : ℝ) :
    A.zeta (w/A.edge) * (if w ≤ A.edge then edgeQ A.χ w v else 0) =
      A.zeta (w/A.edge) * edgeQ A.χ w v := by
  by_cases hw : w ≤ A.edge
  · rw [ite_eq_left hw]
  have he : 0 < A.edge := A.small.2.1
  have ha : 2 ≤ 2*(w/A.edge) := by
    have h : 1 ≤ w/A.edge := (le_div_iff₀ he).mpr (by simpa using (le_of_not_ge hw))
    linarith
  simp [hw, CollisionData.zeta, A.step.2.2 _ ha]

end QG.Scalar.Scattering
