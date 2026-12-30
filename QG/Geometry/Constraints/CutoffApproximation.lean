import QG.Geometry.Constraints.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Approximation in the original sum of weighted spatial derivative norms
by smooth cutoffs identical to the field on growing balls. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

theorem spatial_smooth {f : Function3} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (a : List Axis) (m : ℕ) : ContDiff ℝ m (spatialDerivative f a) := by
  induction a generalizing m with
  | nil => exact hf m
  | cons i a ih =>
    exact partialD_smooth (ih (m + 1)) i

private theorem partialD_congr_nhds {f g : Function3} {x : Space3} (h : f =ᶠ[𝓝 x] g)
    (i : Axis) : partialD f i =ᶠ[𝓝 x] partialD g i :=
  h.fderiv (𝕜 := ℝ) |>.mono fun _ hy => congrArg (fun L : Space3 →L[ℝ] ℝ => L (axis i)) hy

theorem spatial_congr_nhds {f g : Function3} {x : Space3} (h : f =ᶠ[𝓝 x] g)
    (a : List Axis) : spatialDerivative f a =ᶠ[𝓝 x] spatialDerivative g a := by
  induction a with
  | nil => exact h
  | cons i a ih => exact partialD_congr_nhds ih i

private theorem spatial_const_cons (c : ℝ) (i : Axis) (a : List Axis) :
    spatialDerivative (fun _ => c) (i :: a) = 0 := by
  cases a with
  | nil => funext x; simp [spatialDerivative, partialD]
  | cons j a =>
    change partialD (spatialDerivative (fun _ => c) (j :: a)) i = 0
    rw [spatial_const_cons c j a, partialD_zero]

theorem spatial_dilate (f : Function3) (a : List Axis) (c : ℝ) :
    spatialDerivative (fun x => f (c • x)) a =
      fun x => c ^ a.length * spatialDerivative f a (c • x) := by
  induction a with
  | nil => simp [spatialDerivative]
  | cons i a ih =>
    change partialD (spatialDerivative (fun x => f (c • x)) a) i = _
    rw [ih, partialD_scale]
    funext x
    simp only [partialD, spatialDerivative, List.foldr_cons, fderiv_comp_smul,
      smul_apply, smul_eq_mul, List.length_cons, pow_succ, mul_assoc]

private def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private def bump (n : ℕ) : ContDiffBump (0 : Space3) :=
  ⟨radius n, 2 * radius n, radius_pos n, by linarith [radius_pos n]⟩

private def defect (n : ℕ) : Function3 := fun x => 1 - bump n x

private theorem bump_dilate (n : ℕ) (x : Space3) :
    bump n x = bump 0 ((radius n)⁻¹ • x) := by
  simp only [ContDiffBump.apply, bump, sub_zero, mul_div_cancel_right₀ _ (radius_pos n).ne']
  norm_num [radius]

private theorem defect_smooth (n m : ℕ) : ContDiff ℝ m (defect n) :=
  contDiff_const.sub (bump n).contDiff

private theorem defect_dilate (n : ℕ) :
    defect n = fun x => defect 0 ((radius n)⁻¹ • x) := by
  funext x
  simp only [defect, bump_dilate n x]

private theorem defect_outside {x : Space3} (hx : 2 < ‖x‖) :
    defect 0 =ᶠ[𝓝 x] fun _ => 1 := by
  have hb : x ∈ (closedBall (0 : Space3) 2)ᶜ := by simpa [mem_closedBall_iff_norm] using hx
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hb] with y hy
  have hd : (bump 0).rOut ≤ dist y 0 := by
    simpa [bump, radius, mem_closedBall, not_le, dist_zero_right] using le_of_lt
      (show 2 < dist y 0 by simpa [mem_closedBall, not_le] using hy)
  simp [defect, (bump 0).zero_of_le_dist hd]

private theorem cutoff_derivative_bound (a : List Axis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Space3),
      bracket x ^ a.length * ‖spatialDerivative (defect n) a x‖ ≤ C := by
  cases a with
  | nil =>
    refine ⟨1, zero_le_one, fun n x => ?_⟩
    simp only [List.length_nil, pow_zero, one_mul, spatialDerivative, List.foldr_nil, defect]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (bump n).le_one)]
    linarith [(bump n).nonneg' x]
  | cons i a =>
    let l := i :: a
    have hc : Continuous (spatialDerivative (defect 0) l) :=
      (spatial_smooth (defect_smooth 0) l 0).continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space3) 2).bddAbove_image hc.norm.continuousOn
    let C := max 0 M
    have hC : 0 ≤ C := le_max_left _ _
    refine ⟨3 ^ l.length * C, mul_nonneg (by positivity) hC, fun n x => ?_⟩
    let R := radius n
    have hR : 0 < R := radius_pos n
    have hR1 : 1 ≤ R := by dsimp [R, radius]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let y := R⁻¹ • x
    by_cases hy : y ∈ closedBall (0 : Space3) 2
    · have hbound : ‖spatialDerivative (defect 0) l y‖ ≤ C :=
        (hM ⟨y, hy, rfl⟩).trans (le_max_right _ _)
      have hyn : ‖y‖ ≤ 2 := by simpa using mem_closedBall_zero_iff.mp hy
      have hx : ‖x‖ ≤ 2 * R := by
        dsimp [y] at hyn
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul] at hyn
        exact (div_le_iff₀ hR).mp hyn
      have hb : bracket x * R⁻¹ ≤ 3 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hR]
        exact (sqrt_one_add_norm_sq_le x).trans (by linarith)
      change bracket x ^ l.length * ‖spatialDerivative (defect n) l x‖ ≤ _
      rw [defect_dilate n, spatial_dilate, norm_mul,
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) _), ← mul_assoc, ← mul_pow]
      exact mul_le_mul (pow_le_pow_left₀
        (mul_nonneg (bracket_pos x).le (inv_nonneg.mpr hR.le)) hb _) hbound (norm_nonneg _) (by positivity)
    · have hyn : 2 < ‖y‖ := by simpa [mem_closedBall_iff_norm, dist_zero_right] using hy
      have hz : spatialDerivative (defect 0) l y = 0 :=
        ((spatial_congr_nhds (defect_outside hyn) l).eq_of_nhds).trans
          (congrFun (spatial_const_cons 1 i a) y)
      change bracket x ^ l.length * ‖spatialDerivative (defect n) l x‖ ≤ _
      rw [defect_dilate n, spatial_dilate]
      change bracket x ^ l.length * ‖R⁻¹ ^ l.length * spatialDerivative (defect 0) l y‖ ≤ _
      simp [hz, hC]

private def cutoffTest (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f) (n : ℕ) : Test :=
  (HasCompactSupport.mul_left (bump n).hasCompactSupport).toSchwartzMap
    ((contDiff_infty.mpr hf).mul (bump n).contDiff)

private theorem eventually_bump_eq_one (x : Space3) :
    ∀ᶠ n : ℕ in atTop, (⇑(bump n)) =ᶠ[𝓝 x] 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply (bump n).eventuallyEq_one_of_mem_ball
  rw [mem_ball_zero_iff]
  change ‖x‖ < (n : ℝ) + 1
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private theorem eventually_cutoffTest_eq (f : Function3) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (x : Space3) : ∀ᶠ n in atTop, (⇑(cutoffTest f hf n)) =ᶠ[𝓝 x] f := by
  filter_upwards [eventually_bump_eq_one x] with n hn
  filter_upwards [hn] with y hy
  change f y * bump n y = f y
  rw [show bump n y = 1 from hy, mul_one]

/-- Assign each derivative either to the left factor or to the right one,
preserving order and retaining all terms when derivative indices repeat. -/
def productLists : List Axis → List (List Axis × List Axis)
  | [] => [([], [])]
  | i :: a =>
    (productLists a).map (fun p => (i :: p.1, p.2)) ++
      (productLists a).map (fun p => (p.1, i :: p.2))

theorem productLists_spec {a : List Axis} {p : List Axis × List Axis}
    (hp : p ∈ productLists a) : p.1.Sublist a ∧ p.2.Sublist a ∧
    p.1.length + p.2.length = a.length := by
  induction a generalizing p with
  | nil =>
    simp [productLists] at hp
    subst p
    simp
  | cons i a ih =>
    simp only [productLists, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨hleft, hright, hlen⟩ := ih hp
      exact ⟨hleft.cons_cons i, hright.cons i, by simp only [List.length_cons]; omega⟩
    · obtain ⟨hleft, hright, hlen⟩ := ih hp
      exact ⟨hleft.cons i, hright.cons_cons i, by simp only [List.length_cons]; omega⟩

theorem sum_map_eq_finset {α M : Type*} [AddCommMonoid M]
    (l : List α) (F : α → M) :
    (l.map F).sum = ∑ i : Fin l.length, F l[i] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

private theorem partialD_list_sum {α : Type*} (l : List α) (F : α → Function3)
    (hF : ∀ j ∈ l, ContDiff ℝ 1 (F j)) (i : Axis) :
    partialD (fun x => (l.map (fun j => F j x)).sum) i =
      fun x => (l.map (fun j => partialD (F j) i x)).sum := by
  simp_rw [sum_map_eq_finset]
  funext x
  exact partialD_sum _ (f := fun j : Fin l.length => F l[j])
    (fun j _ => (hF l[j] (List.getElem_mem _)).differentiable one_ne_zero x) i

theorem spatial_product {f g : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) (a : List Axis) :
    spatialDerivative (fun x => f x * g x) a = fun x =>
      ((productLists a).map (fun p => spatialDerivative f p.1 x *
        spatialDerivative g p.2 x)).sum := by
  induction a with
  | nil => simp [spatialDerivative, productLists]
  | cons i a ih =>
    change partialD (spatialDerivative (fun x => f x * g x) a) i = _
    rw [ih, partialD_list_sum (productLists a)
      (fun p x => spatialDerivative f p.1 x * spatialDerivative g p.2 x)
      (fun p _ => (spatial_smooth hf p.1 1).mul (spatial_smooth hg p.2 1))]
    funext x
    simp only [productLists, List.map_append, List.sum_append, List.map_map, Function.comp_apply,
      ← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [partialD_mul ((spatial_smooth hf p.1 1).differentiable one_ne_zero x)
      ((spatial_smooth hg p.2 1).differentiable one_ne_zero x)]
    simp only [spatialDerivative, List.foldr_cons]
    ring

theorem continuous_bracket : Continuous bracket := by
  unfold bracket
  fun_prop

private theorem weighted_list_memLp {s d : ℕ} {f : Function3}
    (h : weightedNorm s (-3 / 4 - (d : ℝ)) f < ∞)
    {a : List Axis} (ha : a.SortedLE) (hl : a.length ≤ s) :
    MemLp (fun x => bracket x ^ (d + a.length) * spatialDerivative f a x) 4 volume := by
  have hnorm := weighted_entry h hl ha.monotone_get
  have hexp : (a.length : ℝ) - (-3 / 4 - (d : ℝ)) - 3 / 4 = ((d + a.length : ℕ) : ℝ) := by
    push_cast
    ring
  rw [List.ofFn_get, hexp] at hnorm
  simpa only [memLp_iff, Real.rpow_natCast, bracket] using hnorm

private theorem tendsto_eLpNorm_four_zero_of_bound {F : ℕ → Function3} {B : Function3}
    (hF : ∀ n, Continuous (F n)) (hB : MemLp B 4 volume)
    (hbound : ∀ n x, ‖F n x‖ ≤ ‖B x‖) (hzero : ∀ x, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n => eLpNorm (F n) 4 volume) atTop (𝓝 0) := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hlim : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ (4 : ℝ) ∂(volume : Measure Space3)) atTop (𝓝 0) := by
    have hdct := tendsto_lintegral_filter_of_dominated_convergence
      (μ := (volume : Measure Space3)) (l := (atTop : Filter ℕ)) (F := fun n x => ‖F n x‖ₑ ^ (4 : ℝ))
      (f := 0) (fun x => ‖B x‖ₑ ^ (4 : ℝ))
    rw [Pi.zero_def, lintegral_zero] at hdct
    apply hdct
    · exact Eventually.of_forall fun n =>
        (ENNReal.continuous_rpow_const.comp (hF n).enorm).measurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x =>
        ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr (hbound n x)) (by norm_num)
    · have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num) hB.eLpNorm_lt_top
      simpa only [h4] using hfin.ne
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hzero x] with n hn
      simp [hn]
  have he (n : ℕ) : eLpNorm (F n) 4 volume =
      (∫⁻ x, ‖F n x‖ₑ ^ (4 : ℝ) ∂(volume : Measure Space3)) ^ (1 / 4 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num) (hF n).aestronglyMeasurable, h4]
  simp_rw [he]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 4 : ℝ))] using
    (ENNReal.continuous_rpow_const (y := 1 / 4)).continuousAt.tendsto.comp hlim

private theorem cutoff_product_term_tendsto {f : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (d : ℕ) (a b : List Axis)
    (hA : MemLp (fun x => bracket x ^ (d + a.length) * spatialDerivative f a x) 4 volume) :
    Tendsto (fun n => eLpNorm (fun x => bracket x ^ (d + (a.length + b.length)) *
      (spatialDerivative f a x * spatialDerivative (defect n) b x)) 4 volume) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcut⟩ := cutoff_derivative_bound b
  refine tendsto_eLpNorm_four_zero_of_bound ?_ (hA.const_smul C) ?_ ?_
  · intro n
    exact (continuous_bracket.pow _).mul ((spatial_smooth hf a 0).continuous.mul
      (spatial_smooth (defect_smooth n) b 0).continuous)
  · intro n x
    change ‖bracket x ^ (d + (a.length + b.length)) *
      (spatialDerivative f a x * spatialDerivative (defect n) b x)‖ ≤
      ‖C * (bracket x ^ (d + a.length) * spatialDerivative f a x)‖
    rw [← Nat.add_assoc, pow_add (bracket x) (d + a.length) b.length]
    simp only [norm_mul, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (pow_nonneg (bracket_pos x).le _)]
    calc
      _ = (bracket x ^ b.length * ‖spatialDerivative (defect n) b x‖) *
          (bracket x ^ (d + a.length) * ‖spatialDerivative f a x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcut n x) (by
        exact mul_nonneg (pow_nonneg (bracket_pos x).le _) (norm_nonneg _))
  · intro x
    filter_upwards [eventually_bump_eq_one x] with n hn
    have hdef : defect n =ᶠ[𝓝 x] 0 := by
      filter_upwards [hn] with y hy
      simp [defect, show bump n y = 1 from hy]
    have hz := (spatial_congr_nhds hdef b).eq_of_nhds
    rw [spatialDerivative_zero] at hz
    simp [hz]

private theorem cutoff_entry_tendsto {s d : ℕ} {f : Function3}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (h : weightedNorm s (-3 / 4 - (d : ℝ)) f < ∞)
    {a : List Axis} (ha : a.SortedLE) (hl : a.length ≤ s) :
    Tendsto (fun n => eLpNorm (fun x => bracket x ^ (d + a.length) *
      spatialDerivative (f - ⇑(cutoffTest f hf n)) a x) 4 volume) atTop (𝓝 0) := by
  let l := productLists a
  let term (n : ℕ) (j : Fin l.length) (x : Space3) :=
    bracket x ^ (d + a.length) * (spatialDerivative f l[j].1 x *
      spatialDerivative (defect n) l[j].2 x)
  have ht (j : Fin l.length) :
      Tendsto (fun n => eLpNorm (term n j) 4 volume) atTop (𝓝 0) := by
    obtain ⟨hleft, _, hlen⟩ := productLists_spec (a := a) (p := l[j]) (List.getElem_mem j.isLt)
    have hsorted : l[j].1.SortedLE :=
      List.sortedLE_iff_pairwise.mpr (ha.pairwise.sublist hleft)
    have hmem := weighted_list_memLp h hsorted (hleft.length_le.trans hl)
    simpa only [term, hlen] using cutoff_product_term_tendsto hf d l[j].1 l[j].2 hmem
  have hsum : Tendsto (fun n => ∑ j : Fin l.length, eLpNorm (term n j) 4 volume)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by simp) fun n => ?_
  have he : f - ⇑(cutoffTest f hf n) = fun x => f x * defect n x := by
    funext x
    change f x - f x * bump n x = _
    simp only [defect, mul_sub, mul_one]
  have hsumfun : (fun x => bracket x ^ (d + a.length) *
      spatialDerivative (f - ⇑(cutoffTest f hf n)) a x) =
        ∑ j : Fin l.length, term n j := by
    funext x
    rw [he, spatial_product hf (defect_smooth n)]
    simp only [sum_map_eq_finset, Finset.mul_sum, Finset.sum_apply, term, l]
  rw [hsumfun]
  exact eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)

theorem exists_schwartz_cutoff_approximation (s d : ℕ) (f : Function3)
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (h : weightedNorm s (-3 / 4 - (d : ℝ)) f < ∞) :
    ∃ g : ℕ → Test,
      Tendsto (fun n => weightedNorm s (-3 / 4 - (d : ℝ)) (f - ⇑(g n))) atTop (𝓝 0) ∧
      ∀ x : Space3, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f := by
  refine ⟨cutoffTest f hf, ?_, eventually_cutoffTest_eq f hf⟩
  let entry (m n : ℕ) (a : Fin m → Axis) :=
    if Monotone a then
      eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ ((m : ℝ) - (-3 / 4 - (d : ℝ)) - 3 / 4) *
        spatialDerivative (f - ⇑(cutoffTest f hf n)) (List.ofFn a) x) 4 volume
    else 0
  have ht (m : ℕ) (hm : m ≤ s) (a : Fin m → Axis) :
      Tendsto (fun n => entry m n a) atTop (𝓝 0) := by
    by_cases ha : Monotone a
    · simp only [entry, ite_eq_left ha]
      have he : (m : ℝ) - (-3 / 4 - (d : ℝ)) - 3 / 4 = ((d + m : ℕ) : ℝ) := by
        push_cast
        ring
      simp only [he, Real.rpow_natCast]
      have ha_len : (List.ofFn a).length ≤ s := by simpa only [List.length_ofFn] using hm
      simpa only [List.length_ofFn, bracket] using cutoff_entry_tendsto hf h ha.sortedLE_ofFn ha_len
    · simp only [entry, ite_eq_right ha]
      exact tendsto_const_nhds
  have hinner (m : ℕ) (hm : m ∈ Finset.range (s + 1)) :
      Tendsto (fun n => ∑ a : Fin m → Axis, entry m n a) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun a _ => ht m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) a)
  simpa only [weightedNorm, Finset.sum_const_zero, entry] using
    tendsto_finsetSum (Finset.range (s + 1)) hinner

end QG.Geometry
