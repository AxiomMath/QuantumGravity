import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Simultaneous derivative bounds under the operations used to assemble
spatial Lebesgue load maps. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace QG.Scalar.Geometry.Dirichlet

variable {ι E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n : ℕ} {U : Set E} {V : Set F} {f : ι → E → F} {g : ι → E → G}

/-- One bound for a family of parameter maps and their derivatives
through the prescribed order on a common domain. -/
structure UniformFrechetBounds (n : ℕ) (U : Set E) (f : ι → E → F) : Prop where
  smooth : ∀ i, ContDiffOn ℝ n (f i) U
  bounds : ∃ C ≥ (0 : ℝ), ∀ i, ∀ x ∈ U, ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (f i) U x‖ ≤ C

namespace UniformFrechetBounds

/-- A common bounded linear postcomposition preserves uniform derivative bounds. -/
theorem clm (hf : UniformFrechetBounds n U f) (hU : UniqueDiffOn ℝ U) (L : F →L[ℝ] G) :
    UniformFrechetBounds n U (fun i => L ∘ f i) := by
  refine ⟨fun i => L.contDiff.comp_contDiffOn (hf.smooth i),?_⟩
  obtain ⟨C,hC,h⟩ := hf.bounds
  refine ⟨‖L‖ * C,mul_nonneg (norm_nonneg _) hC,fun i x hx k hk => ?_⟩
  exact (L.norm_iteratedFDerivWithin_comp_left ((hf.smooth i) x hx) hU hx (by exact_mod_cast hk)).trans
    (mul_le_mul_of_nonneg_left (h i x hx k hk) (norm_nonneg _))

/-- Addition preserves uniform derivative bounds. -/
theorem add {g : ι → E → F} (hf : UniformFrechetBounds n U f) (hg : UniformFrechetBounds n U g)
    (hU : UniqueDiffOn ℝ U) : UniformFrechetBounds n U (fun i x => f i x + g i x) := by
  refine ⟨fun i => (hf.smooth i).add (hg.smooth i),?_⟩
  obtain ⟨C,hC,hfB⟩ := hf.bounds
  obtain ⟨D,hD,hgB⟩ := hg.bounds
  refine ⟨C + D,add_nonneg hC hD,fun i x hx k hk => ?_⟩
  change ‖iteratedFDerivWithin ℝ k (f i + g i) U x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply (((hf.smooth i) x hx).of_le (by exact_mod_cast hk))
    (((hg.smooth i) x hx).of_le (by exact_mod_cast hk)) hU hx]
  exact (norm_add_le _ _).trans (add_le_add (hfB i x hx k hk) (hgB i x hx k hk))

/-- The fixed linear increment and the bounded center of an affine family
control all derivatives on a common ball. -/
theorem affine {r A : ℝ} (_hA : 0 ≤ A) (b : ι → F) (hb : ∀ i, ‖b i‖ ≤ A) (L : E →L[ℝ] F) :
    UniformFrechetBounds n (Metric.ball 0 r) (fun i x => b i + L x) := by
  refine ⟨fun _ => (contDiff_const.add L.contDiff).contDiffOn,?_⟩
  let C := max ‖L‖ (A + ‖L‖ * max 0 r)
  refine ⟨C,(norm_nonneg L).trans (le_max_left _ _),fun i x hx k _ => ?_⟩
  have hr : ‖x‖ ≤ max 0 r := by
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le.trans (le_max_right _ _)
  have hfd : fderiv ℝ (fun x => b i + L x) = fun _ => L :=
    funext fun x => (L.hasFDerivAt.const_add (b i)).fderiv
  rw [iteratedFDerivWithin_of_isOpen _ Metric.isOpen_ball hx]
  rcases k with _ | _ | k
  · rw [norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans ((add_le_add (hb i) ((L.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))).trans (le_max_right _ _))
  · rw [norm_iteratedFDeriv_one,hfd]
    exact le_max_left _ _
  · rw [← norm_iteratedFDeriv_fderiv,hfd,iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact (norm_nonneg L).trans (le_max_left _ _)

/-- A continuous bilinear product preserves uniform derivative bounds. -/
theorem bilinear (hf : UniformFrechetBounds n U f) (hg : UniformFrechetBounds n U g)
    (hU : UniqueDiffOn ℝ U) (L : F →L[ℝ] G →L[ℝ] H) :
    UniformFrechetBounds n U (fun i x => L (f i x) (g i x)) := by
  refine ⟨fun i => (L.contDiff.comp_contDiffOn (hf.smooth i)).clm_apply (hg.smooth i),?_⟩
  obtain ⟨C,hC,hfB⟩ := hf.bounds
  obtain ⟨D,hD,hgB⟩ := hg.bounds
  let B := ‖L‖ * ((2 : ℝ)^n * (C * D))
  refine ⟨B,by positivity,fun i x hx k hk => ?_⟩
  have hb := L.norm_iteratedFDerivWithin_le_of_bilinear (hf.smooth i) (hg.smooth i) hU hx
    (n := k) (by exact_mod_cast hk)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * C * D := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hfB i x hx j (hjk.trans hk)) (by positivity))
        (hgB i x hx (k-j) ((Nat.sub_le k j).trans hk)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^k * (C * D) := by
      simp only [← Finset.sum_mul, mul_assoc, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hC hD)

/-- Composition by one smooth map with bounded derivatives on the whole
range preserves the uniform bounds. -/
theorem comp (hf : UniformFrechetBounds n U f) {L : F → G} (hL : ContDiffOn ℝ n L V)
    (hU : UniqueDiffOn ℝ U) (hV : UniqueDiffOn ℝ V) (hmap : ∀ i, MapsTo (f i) U V)
    {C : ℝ} (hC : 0 ≤ C) (hLC : ∀ i x, x ∈ U → ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k L V (f i x)‖ ≤ C) :
    UniformFrechetBounds n U (fun i => L ∘ f i) := by
  refine ⟨fun i => hL.comp (hf.smooth i) (hmap i),?_⟩
  obtain ⟨D,hD,h⟩ := hf.bounds
  let R := max 1 D
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨(n.factorial : ℝ) * C * R^n,by positivity,fun i x hx k hk => ?_⟩
  have hb := norm_iteratedFDerivWithin_comp_le hL (hf.smooth i) (n := k) (by exact_mod_cast hk)
    hV hU (hmap i) hx (fun j hj => hLC i x hx j (hj.trans hk))
    (D := R) (fun j hj hjk => (h i x hx j (hjk.trans hk)).trans
      ((le_max_right _ _).trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hj)))
  have hn : (k.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hk
  exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right hn hC) (pow_le_pow_right₀ hR hk)
    (by positivity) (by positivity))

/-- A finite sum preserves uniform derivative bounds. -/
theorem sum {α : Type*} {g : α → ι → E → F} (s : Finset α)
    (h : ∀ j ∈ s, UniformFrechetBounds n U (g j)) (hU : UniqueDiffOn ℝ U) :
    UniformFrechetBounds n U (fun i x => ∑ j ∈ s, g j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ => contDiffOn_const,0,le_rfl,fun i x hx k _ => ?_⟩
    cases k with
    | zero => rw [norm_iteratedFDerivWithin_zero,norm_zero]
    | succ k => rw [iteratedFDerivWithin_succ_const,Pi.zero_apply,norm_zero]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) hU

/-- Putting finitely many component maps into one product preserves the bounds. -/
theorem pi {α : Type*} [Fintype α] {G : α → Type*}
    [∀ j, NormedAddCommGroup (G j)] [∀ j, NormedSpace ℝ (G j)]
    {g : ∀ j, ι → E → G j} (h : ∀ j, UniformFrechetBounds n U (g j)) (hU : UniqueDiffOn ℝ U) :
    UniformFrechetBounds n U (fun i x j => g j i x) := by
  classical
  have hs (i : ι) : ContDiffOn ℝ n (fun x j => g j i x) U := contDiffOn_pi.mpr fun j => (h j).smooth i
  refine ⟨hs,?_⟩
  choose C hC hb using fun j => (h j).bounds
  let B := ∑ j, C j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC j
  refine ⟨B,hB,fun i x hx k hk => ?_⟩
  refine ContinuousMultilinearMap.opNorm_le_bound
    (f := iteratedFDerivWithin ℝ k (fun a j => g j i a) U x) hB ?_
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro j
  let L : (∀ j, G j) →L[ℝ] G j := ContinuousLinearMap.proj j
  have he := L.iteratedFDerivWithin_comp_left ((hs i) x hx) hU hx (i := k) (by exact_mod_cast hk)
  have := congrFun (congrArg DFunLike.coe he) v
  change iteratedFDerivWithin ℝ k (g j i) U x v = _ at this
  change ‖L (iteratedFDerivWithin ℝ k (fun a j => g j i a) U x v)‖ ≤ _
  rw [← show iteratedFDerivWithin ℝ k (g j i) U x v =
      L (iteratedFDerivWithin ℝ k (fun a j => g j i a) U x v) from this]
  have hBj := Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ j)
  exact ((iteratedFDerivWithin ℝ k (g j i) U x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hb j i x hx k hk).trans hBj) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end UniformFrechetBounds

end QG.Scalar.Geometry.Dirichlet
