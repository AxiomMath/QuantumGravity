import QG.Geometry.Constraints.Sobolev
import QG.Geometry.Constraints.Hessian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The weighted Hessian estimate on real Schwartz functions. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Geometry

open ScalarModel

private theorem bracket_hasFDerivAt (x : Space3) :
    HasFDerivAt bracket ((1 / (2 * bracket x)) • (2 • innerSL ℝ x)) x := by
  have hs : HasFDerivAt (fun y : Space3 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    rw [← fderiv_norm_sq_apply]
    exact (Function.hasTemperateGrowth_norm_sq Space3).1.differentiable (by simp)
      |>.differentiableAt.hasFDerivAt
  exact (hs.const_add 1).sqrt (by positivity)

private theorem differentiable_bracket : Differentiable ℝ bracket :=
  fun x => (bracket_hasFDerivAt x).differentiableAt

private theorem partialD_bracket (i : Axis) (x : Space3) :
    partialD bracket i x = x i / bracket x := by
  rw [partialD, (bracket_hasFDerivAt x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  field_simp [(bracket_pos x).ne']
  norm_num [nsmul_eq_mul]

private theorem partialD_bracket_pow (n : ℕ) (i : Axis) (x : Space3) :
    partialD (fun y => bracket y ^ n) i x =
      (n : ℝ) * bracket x ^ (n - 1) * (x i / bracket x) := by
  rw [partialD, ((differentiable_bracket x).hasFDerivAt.pow n).fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  change (n : ℝ) * bracket x ^ (n - 1) * partialD bracket i x = _
  rw [partialD_bracket]

private theorem partialD_weight (n : ℕ) (i : Axis) (x : Space3) :
    partialD (fun y => bracket y ^ (n + 2)) i x =
      ((n : ℝ) + 2) * x i * bracket x ^ n := by
  rw [partialD_bracket_pow, show n + 2 - 1 = n + 1 by omega, pow_succ, Nat.cast_add]
  push_cast
  field_simp [(bracket_pos x).ne']

private theorem coord_differentiable (i : Axis) : Differentiable ℝ (fun x : Space3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable

private theorem partialD_coord (i j : Axis) (x : Space3) :
    partialD (fun y => y j) i x = if j = i then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj j : Space3 → ℝ) x (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  simp [axis, EuclideanSpace.proj, PiLp.single_apply]

private theorem norm_coord_partialD_bracket_pow (n : ℕ) (i j : Axis) (x : Space3) :
    ‖x j * partialD (fun y => bracket y ^ n) i x‖ ≤ (n : ℝ) * bracket x ^ n := by
  rw [partialD_bracket_pow]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, norm_mul, norm_div, norm_pow,
      Real.norm_of_nonneg (bracket_pos x).le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      ‖x j‖ * ((n.succ : ℝ) * bracket x ^ n * (‖x i‖ / bracket x)) ≤
          bracket x * ((n.succ : ℝ) * bracket x ^ n * (bracket x / bracket x)) := by
        have hbr := (bracket_pos x).le
        gcongr <;> exact coord_le_bracket x _
      _ = (n.succ : ℝ) * bracket x ^ n.succ := by
        rw [div_self (bracket_pos x).ne', mul_one, pow_succ]
        ring

private def weightBound (n : ℕ) : ℝ := ((n : ℝ) + 2) * ((n : ℝ) + 1)

private theorem weightBound_nonneg (n : ℕ) : 0 ≤ weightBound n := by
  unfold weightBound
  positivity

private theorem norm_partialD_weight (n : ℕ) (i : Axis) (x : Space3) :
    ‖partialD (fun y => bracket y ^ (n + 2)) i x‖ ≤ weightBound n * bracket x ^ (n + 1) := by
  rw [partialD_weight, norm_mul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2),
    norm_pow, Real.norm_of_nonneg (bracket_pos x).le, pow_succ]
  have h := coord_le_bracket x i
  unfold weightBound
  calc
    ((n : ℝ) + 2) * ‖x i‖ * bracket x ^ n ≤
        ((n : ℝ) + 2) * bracket x * bracket x ^ n := by
      have hbr := (bracket_pos x).le
      gcongr
    _ = ((n : ℝ) + 2) * (bracket x ^ n * bracket x) := by ring
    _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (bracket x ^ n * bracket x) := by
      have hbr := (bracket_pos x).le
      exact mul_le_mul_of_nonneg_right (by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem differentiable_partialD_weight (n : ℕ) (i : Axis) :
    Differentiable ℝ (partialD (fun y => bracket y ^ (n + 2)) i) := by
  rw [show partialD (fun y => bracket y ^ (n + 2)) i =
    fun y => ((n : ℝ) + 2) * y i * bracket y ^ n from funext (partialD_weight n i)]
  exact ((coord_differentiable i).const_mul _).mul (differentiable_bracket.pow n)

private theorem norm_partialD_partialD_weight (n : ℕ) (i j : Axis) (x : Space3) :
    ‖partialD (partialD (fun y => bracket y ^ (n + 2)) j) i x‖ ≤
      weightBound n * bracket x ^ n := by
  rw [show partialD (fun y => bracket y ^ (n + 2)) j =
      fun y => ((n : ℝ) + 2) * (y j * bracket y ^ n) from
    funext fun y => by rw [partialD_weight, mul_assoc]]
  rw [partialD_scale]
  dsimp only
  rw [partialD_mul (f := fun y => y j) (g := fun y => bracket y ^ n)
    (coord_differentiable j x) (differentiable_bracket.pow n x), partialD_coord,
    norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 2)]
  have hδ : ‖bracket x ^ n * (if j = i then (1 : ℝ) else 0)‖ ≤ bracket x ^ n := by
    split <;> simp [Real.norm_of_nonneg (pow_nonneg (bracket_pos x).le n),
      pow_nonneg (bracket_pos x).le n]
  unfold weightBound
  calc
    _ ≤ ((n : ℝ) + 2) * ((n : ℝ) * bracket x ^ n + bracket x ^ n) :=
      mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (norm_coord_partialD_bracket_pow n i j x) hδ))
        (by positivity)
    _ = _ := by ring

private def weightError (n : ℕ) (f : Test) (i j : Axis) : Test :=
  testD i (testD j (weightTest (↑(n + 2 : ℕ)) f)) - weightTest (↑(n + 2 : ℕ)) (testD i (testD j f))

private theorem partialD_add_at {g h : Function3} {x : Space3}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (i : Axis) :
    partialD (fun y => g y + h y) i x = partialD g i x + partialD h i x := by
  unfold partialD
  rw [fderiv_fun_add hg hh, add_apply]

private theorem weightError_apply (n : ℕ) (f : Test) (i j : Axis) (x : Space3) :
    weightError n f i j x =
      partialD (partialD (fun y => bracket y ^ (n + 2)) j) i x * f x +
        partialD (fun y => bracket y ^ (n + 2)) j x * partialD f i x +
        partialD (fun y => bracket y ^ (n + 2)) i x * partialD f j x := by
  let w : Function3 := fun y => bracket y ^ (n + 2)
  have hw : Differentiable ℝ w := differentiable_bracket.pow _
  have hwd := differentiable_partialD_weight n j
  have hd : Differentiable ℝ (partialD f j) := (testD j f).differentiable
  have hprod : partialD (weightTest (↑(n + 2 : ℕ)) f) j =
      fun y => w y * partialD f j y + partialD w j y * f y := by
    funext y
    rw [weightTest_nat, partialD_mul (f := w) (g := ⇑f) (hw y) f.differentiableAt, mul_comm (f y)]
  simp only [weightError, sub_apply, testD_apply]
  rw [hprod, weightTest_nat]
  change partialD (fun y => w y * partialD f j y + partialD w j y * f y) i x -
    w x * partialD (partialD f j) i x = _
  rw [partialD_add_at (g := fun y => w y * partialD f j y)
    (h := fun y => partialD w j y * f y)
    ((hw x).mul (hd x)) ((hwd x).mul f.differentiableAt)]
  rw [partialD_mul (hw x) (hd x), partialD_mul (hwd x) f.differentiableAt]
  ring

private theorem norm_weightError (n : ℕ) (f : Test) (i j : Axis) (x : Space3) :
    ‖weightError n f i j x‖ ≤ weightBound n *
      (‖bracket x ^ n * f x‖ + ‖bracket x ^ (n + 1) * testD i f x‖ +
        ‖bracket x ^ (n + 1) * testD j f x‖) := by
  rw [weightError_apply]
  let a := partialD (partialD (fun y => bracket y ^ (n + 2)) j) i x * f x
  let b := partialD (fun y => bracket y ^ (n + 2)) j x * partialD f i x
  let c := partialD (fun y => bracket y ^ (n + 2)) i x * partialD f j x
  refine ((norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)).trans ?_
  dsimp only [a, b, c]
  simp only [norm_mul, norm_pow, Real.norm_of_nonneg (bracket_pos x).le, testD_apply, mul_add]
  have ha := mul_le_mul_of_nonneg_right
    (norm_partialD_partialD_weight n i j x) (norm_nonneg (f x))
  have hb := mul_le_mul_of_nonneg_right
    (norm_partialD_weight n j x) (norm_nonneg (partialD f i x))
  have hc := mul_le_mul_of_nonneg_right
    (norm_partialD_weight n i x) (norm_nonneg (partialD f j x))
  simpa only [mul_assoc] using add_le_add (add_le_add ha hb) hc

private theorem lpNorm_add_three {u v w : Function3}
    (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) :
    lpNorm (u + v + w) 4 volume ≤ lpNorm u 4 volume + lpNorm v 4 volume + lpNorm w 4 volume :=
  (lpNorm_add_le (g := w) (hu.add hv) (by norm_num)).trans
    (add_le_add (lpNorm_add_le (g := v) hu (by norm_num)) le_rfl)

private theorem lpNorm_weighted (n : ℕ) (f : Test) :
    lpNorm (fun x => bracket x ^ n * f x) 4 volume = componentNorm n f := by
  rw [componentNorm_eq, toReal_eLpNorm]

private theorem componentNorm_weightError (n : ℕ) (f : Test) (i j : Axis) :
    componentNorm 0 (weightError n f i j) ≤ weightBound n *
      (componentNorm n f + componentNorm (n + 1) (testD i f) +
        componentNorm (n + 1) (testD j f)) := by
  let u : Function3 := fun x => bracket x ^ n * f x
  let v : Function3 := fun x => bracket x ^ (n + 1) * testD i f x
  let w : Function3 := fun x => bracket x ^ (n + 1) * testD j f x
  let U : Function3 := fun x => ‖u x‖
  let V : Function3 := fun x => ‖v x‖
  let W : Function3 := fun x => ‖w x‖
  have hu : MemLp u 4 volume := memLp_weighted n f
  have hv : MemLp v 4 volume := memLp_weighted (n + 1) (testD i f)
  have hw : MemLp w 4 volume := memLp_weighted (n + 1) (testD j f)
  have hU : MemLp U 4 volume := hu.norm
  have hV : MemLp V 4 volume := hv.norm
  have hW : MemLp W 4 volume := hw.norm
  have hsum : MemLp (U + V + W) 4 volume := (hU.add hV).add hW
  have hscaled : MemLp (weightBound n • (U + V + W)) 4 volume := hsum.const_smul (weightBound n)
  have hpoint (x : Space3) :
      ‖weightError n f i j x‖ ≤ (weightBound n • (U + V + W)) x :=
    norm_weightError n f i j x
  rw [componentNorm_zero, toReal_eLpNorm]
  calc
    _ ≤ lpNorm (weightBound n • (U + V + W)) 4 volume := lpNorm_mono_real hscaled hpoint
    _ = weightBound n * lpNorm (U + V + W) 4 volume := by
      rw [lpNorm_const_smul]
      change ‖weightBound n‖ * _ = _
      rw [Real.norm_of_nonneg (weightBound_nonneg n)]
    _ ≤ weightBound n * (lpNorm U 4 volume + lpNorm V 4 volume + lpNorm W 4 volume) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_three (w := W) hU hV) (weightBound_nonneg n)
    _ = _ := by
      have hUn := (lpNorm_norm hu.aestronglyMeasurable 4).trans (lpNorm_weighted n f)
      have hVn := (lpNorm_norm hv.aestronglyMeasurable 4).trans (lpNorm_weighted (n + 1) (testD i f))
      have hWn := (lpNorm_norm hw.aestronglyMeasurable 4).trans (lpNorm_weighted (n + 1) (testD j f))
      change weightBound n * (lpNorm (fun x => ‖u x‖) 4 volume +
        lpNorm (fun x => ‖v x‖) 4 volume + lpNorm (fun x => ‖w x‖) 4 volume) = _
      rw [hUn, hVn, hWn]

private theorem componentNorm_weightTest (n : ℕ) (f : Test) :
    componentNorm 0 (weightTest n f) = componentNorm n f := by
  rw [componentNorm_zero, componentNorm_eq, weightTest_nat]

private theorem componentNorm_add_le (n : ℕ) (f g : Test) :
    componentNorm n (f + g) ≤ componentNorm n f + componentNorm n g := by
  simpa only [componentNorm, map_add] using norm_add_le (weightedL4 n f) (weightedL4 n g)

private theorem componentNorm_sub_le (n : ℕ) (f g : Test) :
    componentNorm n (f - g) ≤ componentNorm n f + componentNorm n g := by
  simpa only [componentNorm, map_sub] using norm_sub_le (weightedL4 n f) (weightedL4 n g)

private theorem componentNorm_sum_le (n : ℕ) (f : Axis → Test) :
    componentNorm n (∑ i, f i) ≤ ∑ i, componentNorm n (f i) := by
  simpa only [componentNorm, map_sum] using norm_sum_le Finset.univ (fun i => weightedL4 n (f i))

private theorem testLap_weightTest (n : ℕ) (f : Test) :
    testLap (weightTest (↑(n + 2 : ℕ)) f) =
      weightTest (↑(n + 2 : ℕ)) (testLap f) + ∑ i, weightError n f i i := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sum, weightError,
    Finset.sum_sub_distrib]
  abel

/-- The weighted Hessian is controlled by the weighted Laplacian and the
lower-order weighted norms on Schwartz data. -/
theorem weighted_hessian (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (i j : Axis),
    componentNorm (n + 2) (testD i (testD j f)) ≤ C *
      (componentNorm (n + 2) (testLap f) + componentNorm n f +
        ∑ a, componentNorm (n + 1) (testD a f)) := by
  obtain ⟨K, hK, hessian⟩ := hessian_L4
  refine ⟨K + (6 * K + 2) * weightBound n,
    add_pos_of_pos_of_nonneg hK (mul_nonneg (by positivity) (weightBound_nonneg n)),
    fun f i j => ?_⟩
  let G := ∑ a : Axis, componentNorm (n + 1) (testD a f)
  let F := componentNorm n f
  let L := componentNorm (n + 2) (testLap f)
  let M := weightBound n
  have hG : 0 ≤ G := Finset.sum_nonneg fun a _ => componentNorm_nonneg _ _
  have hF : 0 ≤ F := componentNorm_nonneg _ _
  have hL : 0 ≤ L := componentNorm_nonneg _ _
  have hM : 0 ≤ M := weightBound_nonneg _
  have hD (a : Axis) : componentNorm (n + 1) (testD a f) ≤ G :=
    Finset.single_le_sum (fun b _ => componentNorm_nonneg (n + 1) (testD b f)) (Finset.mem_univ a)
  have herr (a b : Axis) : componentNorm 0 (weightError n f a b) ≤ M * (F + 2 * G) := by
    refine (componentNorm_weightError n f a b).trans (mul_le_mul_of_nonneg_left ?_ hM)
    linarith [hD a, hD b]
  have htrace : componentNorm 0 (testLap (weightTest (↑(n + 2 : ℕ)) f)) ≤
      L + 3 * (M * (F + 2 * G)) := by
    rw [testLap_weightTest]
    refine (componentNorm_add_le 0 _ _).trans ?_
    rw [componentNorm_weightTest]
    apply add_le_add_right
    refine (componentNorm_sum_le 0 _).trans ?_
    have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => herr a a)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using he
  have hess := hessian (weightTest (↑(n + 2 : ℕ)) f) i j
  simp_rw [← componentNorm_zero] at hess
  have hmain := hess.trans (mul_le_mul_of_nonneg_left htrace hK.le)
  have hrew : weightTest (↑(n + 2 : ℕ)) (testD i (testD j f)) =
      testD i (testD j (weightTest (↑(n + 2 : ℕ)) f)) - weightError n f i j := by
    unfold weightError
    abel
  rw [← componentNorm_weightTest, hrew]
  refine (componentNorm_sub_le 0 _ _).trans ((add_le_add hmain (herr i j)).trans ?_)
  change K * (L + 3 * (M * (F + 2 * G))) + M * (F + 2 * G) ≤
    (K + (6 * K + 2) * M) * (L + F + G)
  nlinarith only [mul_nonneg hK.le hF, mul_nonneg hK.le hG, mul_nonneg hM hF,
    mul_nonneg hM hL, mul_nonneg (mul_nonneg hK.le hM) hF,
    mul_nonneg (mul_nonneg hK.le hM) hL]

end QG.Geometry
